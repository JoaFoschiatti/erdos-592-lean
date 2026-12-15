import Rondas

/-!
# Contar las dobles reales en un registro que ha pasado las tres lecturas

Cada final de un actor cuenta en los dos pares a los que pertenece.
Los otros eventos cuentan una vez salvo si son dobles. La cuenta se
deduce de las proyecciones por reducción de tramos, sin usar cómo se
encontró el registro.
-/
namespace Particion592.Prefijos
open Reflejo

def cabezaDe (s : Diario) := s.head?.map Prod.fst

def bloques : Diario → Nat
  | [] => 0
  | a::s => bloques s + if cabezaDe s = some a.1 then 0 else 1

variable {i j k : Actor} {s l t : Diario} {p : Estado} {e : Evento}

theorem unir_igual (u : Diario) (i : Actor) (a b : Nat) (s : Diario) :
    cabezaDe (u ++ (i,a)::(i,b)::s)=cabezaDe (u ++ (i,max a b)::s) ∧
    bloques (u ++ (i,a)::(i,b)::s)=bloques (u ++ (i,max a b)::s) := by
  induction u with
  | nil => simp [bloques,cabezaDe]
  | cons v u ih =>
    simp only [List.cons_append,bloques,ih.1,ih.2,and_true]
    rfl

theorem por_uniones (h : Reduce s t) : bloques s=bloques t := by
  induction h with
  | quieto => rfl
  | unir u i a b s _ ih => exact (unir_igual u i a b s).2.trans ih

theorem representa_bloques (h : Representa s t) :
    cabezaDe s=cabezaDe t ∧ bloques s=bloques t := by
  induction h with
  | fin => exact ⟨rfl,rfl⟩
  | paso _ _ ih =>
    simp only [bloques,ih.1,ih.2,and_true]
    rfl

theorem alterna_cola {a : Accion} (h : alterna i j (a::s)) : alterna j i s := by
  intro k hk
  have u : k+1 < (a::s).length := Nat.succ_lt_succ hk
  rw [← List.getElem_cons_succ (a:=a),h _ u]
  split <;> split <;> first | rfl | omega
  exact u

theorem alterna_bloques (h : alterna i j s) (v : i≠j) : bloques s=s.length := by
  induction s generalizing i j with
  | nil => rfl
  | cons a s ih =>
    have eq : cabezaDe s≠some a.1 := by
      cases s with
      | nil => simp [cabezaDe]
      | cons b s =>
        have p : a.1=i := h 0 (by simp)
        have q : b.1=j := h 1 (by simp)
        simp [cabezaDe,p,q,Ne.symm v]
    rw [bloques,ite_eq_right eq,ih (alterna_cola h) (Ne.symm v),List.length_cons]

theorem medir_vista {w : List Nat} (v : i≠j) (h : vista i j w s) :
    bloques (observar i j s) = w.length+4 := by
  obtain ⟨l,t,h1,h2,h3,h4⟩ := h
  rw [por_uniones h1,(representa_bloques h2).2,alterna_bloques h3 v]
  have u := congrArg List.length h4
  simp at u
  omega

def aparece_par (e : Evento) (i j : Actor) :=
  (e.actor=i ∧ (e.finaliza || e.cede j)=true) ∨
    (e.actor=j ∧ (e.finaliza || e.cede i)=true)

instance (e : Evento) (i j : Actor) : Decidable (aparece_par e i j) := by
  unfold aparece_par
  infer_instance

def uno (e : Evento) (i j : Actor) := if aparece_par e i j then 1 else 0

theorem cabeza_primero (s : Diario) (i j : Actor) (h : tiene i s) :
    cabezaDe (observar i j s) = some (primero i j s) := by
  induction s with
  | nil => simp [tiene] at h
  | cons a s ih =>
    by_cases v : a.1=i ∨ a.1=j
    · simp [observar,cabezaDe,primero,v]
    have w : tiene i s := by simpa [tiene,show a.1≠i from fun l => v (.inl l)] using h
    simpa [observar,primero,v] using ih w

theorem sin_primero (h : tiene i s=false) (j : Actor) :
    cabezaDe (observar i j s) ≠ some i := by
  intro eq
  have v : tiene i (observar i j s) := by
    generalize observar i j s = l at eq ⊢
    cases l with
    | nil => simp [cabezaDe] at eq
    | cons a s =>
      have g : a.1=i := by simpa [cabezaDe] using eq
      simp [tiene,g]
  have q := tiene_original v
  rw [h] at q
  contradiction

theorem sumar_primero (s : Diario) (i j : Actor) (n : Nat) (v : i≠j) :
    bloques (observar i j ((i,n)::s)) = bloques (observar i j s) + uno (evento i s) i j := by
  have e : observar i j ((i,n)::s)=(i,n)::observar i j s := by simp [observar]
  rw [e,bloques]
  cases h : tiene i s with
  | false => simp [sin_primero h j,uno,aparece_par,evento,h]
  | true =>
    rw [cabeza_primero _ _ _ h]
    rcases primero_dos s i j with r|r <;> simp [uno,aparece_par,evento,h,r,v,Ne.symm v]

theorem sumar (s : Diario) (i j : Actor) (a : Accion) (v : i≠j) :
    bloques (observar i j (a::s)) = bloques (observar i j s) + uno (evento a.1 s) i j := by
  obtain ⟨k,n⟩ := a
  by_cases l : k=i
  · subst k;exact sumar_primero s i j n v
  by_cases r : k=j
  · subst k
    have u : ∀ l, observar i j l=observar j i l := by
      intro l
      simp only [observar,or_comm]
    rw [u,u,sumar_primero s _ _ n (Ne.symm v)]
    simp [uno,aparece_par,or_comm]
  simp [observar,uno,aparece_par,evento,l,r]

def vistas (e : Evento) := uno e 0 1 + uno e 0 2 + uno e 1 2
def marcaDoble (e : Evento) := if e.finaliza=false ∧ vistas e=2 then 1 else 0
def dobles (l : Historia) := (l.map marcaDoble).sum
def finales (l : Historia) := (l.map fun e => e.finaliza.toNat).sum

theorem tres (i : Actor) : i=0 ∨ i=1 ∨ i=2 := by
  simp only [Fin.ext_iff]
  change i.val=0 ∨ i.val=1 ∨ i.val=2
  omega

theorem numero_evento (h : p.legal e) : vistas e=1+marcaDoble e+e.finaliza.toNat := by
  have g : e.finaliza=true ∨ ∃ i, i≠e.actor ∧ e.cede i=true := by
    rcases h.2 with r|⟨i,n,_,w⟩
    · exact .inl r
    · exact .inr ⟨i,n,w⟩
  obtain ⟨a,b,c⟩ := e
  rcases tres a with rfl|rfl|rfl <;> cases b <;>
    cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
      (first | decide | (simp [marcaDoble,vistas,uno,aparece_par,h0,h1,h2] at g ⊢))
  all_goals
    obtain ⟨i,q,k⟩ := g
    rcases tres i with rfl|rfl|rfl <;> simp_all

def vivos (s : Diario) := (tiene 0 s).toNat+(tiene 1 s).toNat+(tiene 2 s).toNat

theorem sube_vivos (a : Accion) (s : Diario) :
    vivos (a::s) = (evento a.1 s).finaliza.toNat + vivos s := by
  have aux (i) : tiene i (a::s) = (decide (a.1=i) || tiene i s) := by simp [tiene]
  unfold vivos
  simp only [aux,evento]
  rcases tres a.1 with e|e|e <;> rw [e] <;>
    cases h : tiene 0 s <;> cases u : tiene 1 s <;> cases w : tiene 2 s <;> decide

theorem suma_finales (s : Diario) : finales (anotar s)=vivos s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold finales at *
    rw [anotar,List.map_cons,List.sum_cons,ih,sube_vivos]

theorem recuento (h : cambios s) (r : Concuerda p s) :
    bloques (observar 0 1 s) + bloques (observar 0 2 s) + bloques (observar 1 2 s) =
    s.length + dobles (anotar s) + vivos s := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih =>
    have l := numero_evento (habilitado r h)
    have t : cambios s := by
      cases s with
      | nil => trivial
      | cons => exact h.2
    have f := ih t (seguir r)
    rw [sumar _ _ _ _ (by decide),sumar _ 0 2 a (by decide),sumar _ 1 2 a (by decide)]
    rw [sube_vivos,List.length_cons,anotar]
    unfold vistas at l
    unfold dobles at f ⊢
    rw [List.map_cons,List.sum_cons]
    omega

theorem coste_exacto {u v w : List Nat} (a : vista 0 1 u s) (b : vista 0 2 v s)
    (c : vista 1 2 w s) (h : cambios s) : costeTres u v w s = dobles (anotar s) := by
  have r := arranque a b c
  have t := recuento h r
  rw [medir_vista (by decide) a,medir_vista (by decide) b,medir_vista (by decide) c] at t
  have num : vivos s=3 := by
    unfold vivos
    rw [← r.1,← r.1,← r.1]
    rfl
  have lim : 3 ≤ s.length := by
    have q : (anotar s).length = s.length := by
      clear a b c h r t num
      induction s with
      | nil => rfl
      | cons a s ih => simp only [anotar,List.length_cons,ih]
    rw [← q,← num,← suma_finales]
    generalize anotar s = l
    clear a b c h r t num q
    unfold finales
    induction l with
    | nil => exact Nat.le_refl 0
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      cases a.finaliza <;> simp <;> omega
  unfold costeTres
  omega

theorem ejecucion_de_tres {D : Nat} {x y z : List Nat} (h : compatible x y z D) :
    ∃ s, total inicial (anotar s) ∧ cambios s ∧ Rango s ∧ vista 0 1 x s ∧
      vista 0 2 y s ∧ vista 1 2 z s ∧ dobles (anotar s) ≤ D := by
  obtain ⟨s,f,c,r,t,u,v,b⟩ := de_mezcla h
  rw [coste_exacto t u v c] at b
  exact ⟨s,f,c,r,t,u,v,b⟩

end Particion592.Prefijos
#print axioms Particion592.Prefijos.coste_exacto
#print axioms Particion592.Prefijos.ejecucion_de_tres
