import RegistroFinito

/-!
# El máximo sobre tramos es independiente del orden de reducción

Una vez que la lista de actores alterna, cada acción observada de
un actor constituye ya un tramo completo.
-/
namespace Particion592.Interaccion.Arboles
open Reflejo Prefijos

variable {s t l : Diario} {i j a : Actor} {x y z : List Nat}

theorem subir_max (a b : Nat) (s : List Nat) :
    subirDato a (subirDato b s)=subirDato (max a b) s := by
  cases s <;> simp [subirDato,Nat.max_assoc]

theorem dos_medidas (p : Diario) (x i : Actor) (a b : Nat) (s : Diario) :
    medidas i (p++(x,a)::(x,b)::s)=medidas i (p++(x,max a b)::s) := by
  induction p with
  | nil =>
    simp only [List.nil_append,medidas]
    by_cases e : x=i
    · subst x
      rw [show cabezaDe ((i,b)::s)=some i from rfl]
      simp only [↓reduceIte]
      split
      · exact subir_max _ _ _
      rfl
    simp [e]
  | cons z p ih =>
    obtain ⟨k,n⟩ := z
    rw [List.cons_append,List.cons_append,medidas,medidas,ih,(unir_igual p x a b s).1]

theorem reducir_medidas (h : Reduce s t) (i : Actor) : medidas i s=medidas i t := by
  induction h with
  | quieto => rfl
  | unir p x a b s _ ih => exact (dos_medidas p x i a b s).trans ih

def cortesPar : List Nat → List Nat × List Nat
  | [] => ([],[])
  | n::l => let p := cortesPar l; (n::p.2,p.1)

inductive Iguales : List Nat → List Nat → Prop where
  | nil : Iguales [] []
  | paso {a b x y} : (b=4 ∨ a=b) → Iguales x y → Iguales (a::x) (b::y)

theorem alterna_medidas (h : Representa s t) (v : alterna i j t) (ne : i≠j) :
    Iguales (medidas i s) (cortesPar (t.map Prod.snd)).1 ∧
    Iguales (medidas j s) (cortesPar (t.map Prod.snd)).2 := by
  induction h generalizing i j with
  | fin => exact ⟨.nil,.nil⟩
  | @paso x h k l t r q ih =>
    have eq : x=i := v 0 (by simp)
    subst x
    have m := alterna_cola v
    obtain ⟨a,b⟩ := ih m ne.symm
    have f : cabezaDe l≠some i := by
      rw [(representa_bloques q).1]
      cases t with
      | nil => simp [cabezaDe]
      | cons z t =>
        have u : z.1=j := m 0 (by simp)
        simp [cabezaDe,u,ne.symm]
    rw [medidas,medidas,ite_eq_right ne,ite_eq_left rfl,ite_eq_right f]
    exact ⟨.paso r b,a⟩

theorem leer_vista {w : List Nat} (h : Reflejo.vista i j w s) (ne : i≠j) :
    Iguales (medidas i (observar i j s)) (cortesPar ([4,4]++w++[4,4])).1 ∧
    Iguales (medidas j (observar i j s)) (cortesPar ([4,4]++w++[4,4])).2 := by
  obtain ⟨l,t,a,b,c,e⟩ := h
  rw [reducir_medidas a,reducir_medidas a,← e]
  exact alterna_medidas b c ne

theorem Iguales.hasta_fin (h : Iguales x (y++[4])) (m : ∀ a ∈ y, a<4) :
    ∃ k, x=y++[k] := by
  induction y generalizing x with
  | nil =>
    cases h with
    | paso _ t => cases t;exact ⟨_,rfl⟩
  | cons a l ih =>
    obtain ⟨b,v⟩ := List.forall_mem_cons.mp m
    cases h with
    | paso e t =>
      obtain rfl := e.resolve_left (Nat.ne_of_lt b)
      obtain ⟨k,rfl⟩ := ih t v
      exact ⟨k,rfl⟩

theorem Iguales.interior {m : Forma3} (h : Iguales x (4::(guia3 m ++ [4]))) :
    coincide guia3 (some m) x.dropLast := by
  cases h with
  | @paso k _ _ _ _ t =>
    obtain ⟨_,rfl⟩ := t.hasta_fin (fun _ u => (entre3 m _ u).2)
    refine ⟨k,?_⟩
    rw [← List.cons_append,List.dropLast_concat]

theorem observar_sim (s : Diario) (i j : Actor) :
    observar i j s=observar j i s := by simp only [observar,or_comm]

end Particion592.Interaccion.Arboles
#print axioms Particion592.Interaccion.Arboles.leer_vista
