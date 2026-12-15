import TresPartidas
import Guia

/-!
# Proyecciones de una historia a las dos vistas de un actor
-/
namespace Particion592.Interaccion
open Prefijos Reflejo

variable {i j k : Actor} {s : Prefijos.Estado} {e : Evento} {p : Parte}
variable {n : Nat} {x y : Partes}

def notar (n : Nat) (l : Historia) : Lista := l.map (fun e => ⟨n,e⟩)

def enumerar (i : Actor) : Nat → List Historia → Lista
  | _, [] => []
  | n, h::u => notar n (ver i h) ++ enumerar i (n+1) u

def lista (i j : Actor) (n : Nat) (x : Partes) :=
  enumerar i n (proyeccion (par i j) x)

theorem lista_cons (i j : Actor) (n : Nat) (p : Parte) (x : Partes) :
    lista i j n (p::x) = notar n (ver i (visible (par i j) p)) ++ lista i j (n+1) x := rfl

theorem le_enumerar {z : Senal} {l : List Historia} (h : z ∈ enumerar i n l) :
    n ≤ z.tiempo := by
  induction l generalizing n with
  | nil => contradiction
  | cons p l ih =>
    rw [enumerar,List.mem_append] at h
    rcases h with v|v
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp v
      exact Nat.le_refl _
    exact Nat.le_of_succ_le (ih v)

theorem siempre (p : Prefijos.Estado) (e : Evento) (h : p.legal e) :
    mira (par e.actor (izq e.actor)) e=true ∨ mira (par e.actor (der e.actor)) e=true := by
  have l : 1 ≤ vistas e := by rw [numero_evento h];omega
  generalize u : e.actor = i
  rcases Prefijos.tres i with rfl|rfl|rfl
  · change mira 0 e=true ∨ mira 1 e=true
    have b : ¬ aparece_par e 1 2 := by simp [aparece_par,u]
    unfold vistas uno at l
    simp only [ite_eq_right b] at l
    by_cases q : aparece_par e 0 1
    · left; simp [mira,q]
    by_cases g : aparece_par e 0 2
    · right; simp [mira,g]
    simp [q,g] at l
  · change mira 0 e=true ∨ mira 2 e=true
    have b : ¬ aparece_par e 0 2 := by simp [aparece_par,u]
    unfold vistas uno at l
    simp only [ite_eq_right b] at l
    by_cases q : aparece_par e 0 1
    · left;simp [mira,q]
    by_cases g : aparece_par e 1 2
    · right;simp [mira,g]
    simp [q,g] at l
  · change mira 1 e=true ∨ mira 2 e=true
    have b : ¬ aparece_par e 0 1 := by simp [aparece_par,u]
    unfold vistas uno at l
    simp only [ite_eq_right b] at l
    by_cases q : aparece_par e 0 2
    · left;simp [mira,q]
    by_cases g : aparece_par e 1 2
    · right;simp [mira,g]
    simp [q,g] at l

theorem se_ve {l : Historia} (p : Lectura s l) (v : e ∈ l) (a : e.actor=i) :
    mira (par i (izq i)) e=true ∨ mira (par i (der i)) e=true := by
  subst i
  induction p with
  | vacia => contradiction
  | mas u _ ih =>
    rcases List.mem_cons.mp v with rfl|k
    · exact siempre _ _ u
    exact ih k

theorem contiene {l : Historia} (h : ∀ e ∈ l, e.actor=i → mira k e=true) :
    ver i (l.filter (mira k))=ver i l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have f := ih (fun e he => h e (List.mem_cons_of_mem a he))
    unfold ver at f ⊢
    by_cases u : mira k a = true
    · simp [List.filter_cons,u,f]
    have g : a.actor≠i := fun t => u (h a List.mem_cons_self t)
    simp [u,g,f]

def coloca (i j : Actor) (p : Parte) := ver i (visible (par i j) p)

theorem dividir_parte (i : Actor) (h : Lectura s p.datos) :
    (coloca i (izq i) p = ver i p.datos ∧ coloca i (der i) p = []) ∨
    (coloca i (der i) p = ver i p.datos ∧ coloca i (izq i) p = []) ∨
    (∃ e, coloca i (izq i) p = [e] ∧ coloca i (der i) p = [e] ∧ ver i p.datos=[e]) := by
  by_cases a : visible (par i (izq i)) p = []
  · right;left
    refine ⟨contiene (fun e he eq => ?_),by rw [coloca,a];rfl⟩
    exact (se_ve h he eq).resolve_left (List.filter_eq_nil_iff.mp a e he)
  by_cases b : visible (par i (der i)) p = []
  · left
    refine ⟨contiene (fun e he eq => ?_),by rw [coloca,b];rfl⟩
    exact (se_ve h he eq).resolve_right (List.filter_eq_nil_iff.mp b e he)
  have v := p.vale
  cases k : p.clase with
  | libre l =>
    have ne : ∀ i, par i (izq i) ≠ par i (der i) := by decide
    have eq1 : par i (izq i) = l :=
      Classical.byContradiction (fun t => a (invisible k t))
    have eq2 : par i (der i) = l :=
      Classical.byContradiction (fun t => b (invisible k t))
    exact (ne i (eq1.trans eq2.symm)).elim
  | fija e =>
    rw [k] at v
    have sol : p.datos=[e] := v.2
    have l (q : Actor) (f : visible q p≠[]) : visible q p=p.datos := by
      unfold visible at *
      rw [sol] at f ⊢
      cases u : mira q e <;> simp [u] at *
    unfold coloca
    rw [l _ a,l _ b,sol]
    by_cases q : e.actor=i
    · exact .inr (.inr ⟨e,by simp [ver,q]⟩)
    exact .inl ⟨rfl,by simp [ver,q]⟩

theorem unir1 (r : Historia) (x y : Lista) (h : ∀ z ∈ y, n<z.tiempo) :
    juntos (notar n r ++ x) y = r ++ juntos x y := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases y with
    | nil => cases x <;> simp [juntos,mezclar,notar,Function.comp_def]
    | cons b y =>
      have u := h b List.mem_cons_self
      unfold juntos at *
      simp only [notar,List.map_cons,List.cons_append,mezclar,ite_eq_left u]
      exact congrArg (a :: ·) ih

theorem unir2 (r : Historia) (x y : Lista) (h : ∀ z ∈ x, n<z.tiempo) :
    juntos x (notar n r ++ y) = r ++ juntos x y := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    cases x with
    | nil => simp [juntos,mezclar,notar,Function.comp_def]
    | cons b x =>
      have u := h b List.mem_cons_self
      have v : ¬b.tiempo<n := by omega
      unfold juntos at *
      simp only [notar,List.map_cons,List.cons_append,mezclar,ite_eq_right v,ite_eq_left u]
      exact congrArg (a :: ·) ih

theorem intercalar (i : Actor) (u : Lectura s (concatenar x)) (n : Nat) :
    juntos (lista i (izq i) n x) (lista i (der i) n x) = ver i (concatenar x) := by
  induction x generalizing n s with
  | nil => simp [lista,proyeccion,enumerar,juntos,mezclar,ver,concatenar]
  | cons p x ih =>
    obtain ⟨q,h⟩ := lector.mp (show Lectura s (p.datos ++ concatenar x) from u)
    have a (j : Actor) : ∀ z ∈ lista i j (n+1) x, n < z.tiempo :=
      fun _ hz => le_enumerar hz
    have r : ver i (concatenar (p::x))=ver i p.datos++ver i (concatenar x) := by
      simp only [ver,concat_cons,List.filter_append]
    rw [r,← ih h (n+1),lista_cons,lista_cons i (der i)]
    change juntos (notar n (coloca i (izq i) p) ++ _) (notar n (coloca i (der i) p) ++ _) = _
    rcases dividir_parte i q with ⟨l,t⟩|⟨l,t⟩|⟨e,l,t,v⟩
    · rw [l,t]
      exact unir1 _ _ _ (a _)
    · rw [l,t]
      exact unir2 _ _ _ (a _)
    · rw [l,t,v]
      exact salen _ _ ⟨n,e⟩

end Particion592.Interaccion
#print axioms Particion592.Interaccion.intercalar
