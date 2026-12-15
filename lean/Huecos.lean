import Hileras

/-!
# Inserción de los hijos no seleccionados

Si las dos máscaras eligen el mismo índice de la tupla, las dos
tareas usan el mismo hijo físico. Los índices restantes se completan
sin marcas en la vista correspondiente.
-/
noncomputable section
open Filter Set
namespace Particion592.Interaccion
open Reflejo Proceso Tuplas

variable {A : Type} {μ : Ultrafilter A} {i a b : Actor} {n k : Nat}
  {j : List ℕ} {p q : List Bool} {l t : List (Rama A)}

def llenar (μ : Ultrafilter A) : ℕ → ℕ → List ℕ → List (Rama A) → List (Rama A)
  | 0,_,_,_ => []
  | n+1,k,[],l => blanca μ :: llenar μ n (k+1) [] l
  | n+1,k,j,[] => blanca μ :: llenar μ n (k+1) j []
  | n+1,k,m::j,x::l => if k=m then x :: llenar μ n (k+1) j l
      else blanca μ :: llenar μ n (k+1) (m::j) (x::l)

theorem llenar_hueco (e : k ∉ j) (l : List (Rama A)) :
    llenar μ (n+1) k j l = blanca μ :: llenar μ n (k+1) j l := by
  cases j with
  | nil => rfl
  | cons m j =>
    cases l with
    | nil => rfl
    | cons x l => simp only [llenar,ite_eq_right (not_or.mp (mt List.mem_cons.mpr e)).1]

theorem llenar_activo (x : Rama A) :
    llenar μ (n+1) k (k::j) (x::l) = x :: llenar μ n (k+1) j l := by
  simp only [llenar,↓reduceIte]

theorem llenar_largo (n k : Nat) (j : List ℕ) (l : List (Rama A)) :
    (llenar μ n k j l).length=n := by
  induction n generalizing k j l with
  | zero => rfl
  | succ n ih =>
    cases j <;> cases l <;> simp only [llenar]
    all_goals first | simp only [List.length_cons,ih] | (split <;> simp only [List.length_cons,ih])

theorem llenar_correcta (n k : Nat) (j : List ℕ) (h : correcta μ l) :
    correcta μ (llenar μ n k j l) := by
  induction n generalizing k j l with
  | zero => simp [llenar,correcta]
  | succ n ih =>
    cases j with
    | nil => exact correcta_cons.mpr ⟨blanca_valida _,ih _ _ h⟩
    | cons m j =>
      cases l with
      | nil => exact correcta_cons.mpr ⟨blanca_valida _,ih _ _ h⟩
      | cons x l =>
        rw [llenar]
        split
        · exact correcta_cons.mpr ⟨(correcta_cons.mp h).1,ih _ _ (correcta_cons.mp h).2⟩
        exact correcta_cons.mpr ⟨blanca_valida _,ih _ _ h⟩

theorem llenar_zona (n k : Nat) (j : List ℕ) (l : List (Rama A)) :
    zona (llenar μ n k j l) ⊆ zona l := by
  induction n generalizing k j l with
  | zero => exact empty_subset _
  | succ n ih =>
    cases j with
    | nil => exact zona_cons.mpr ⟨empty_subset _,ih _ _ _⟩
    | cons m j =>
      cases l with
      | nil => exact zona_cons.mpr ⟨empty_subset _,ih _ _ _⟩
      | cons x l =>
        rw [llenar]
        split
        · exact zona_cons.mpr ⟨subset_union_left,(ih _ _ _).trans subset_union_right⟩
        exact zona_cons.mpr ⟨empty_subset _,ih _ _ _⟩

theorem en_subtupla (p : List Bool) (e : k ∉ j) : k ∉ Tuplas.elegir p j := by
  induction p generalizing j with
  | nil => simp [Tuplas.elegir]
  | cons b p ih =>
    cases j with
    | nil => simp [Tuplas.elegir]
    | cons m j =>
      obtain ⟨t,r⟩ := not_or.mp (mt List.mem_cons.mpr e)
      cases b
      · exact ih r
      exact mt List.mem_cons.mp (not_or.mpr ⟨t,ih r⟩)

theorem lleno (h : Alinea i a b μ l t p q) (len : j.length=p.length)
    (ord : j.Pairwise (· < ·)) (lo : ∀ v ∈ j, k ≤ v) (hi : ∀ v ∈ j, v < k+n) :
    Paralelas i a b μ (llenar μ n k (Tuplas.elegir p j) l) (llenar μ n k (Tuplas.elegir q j) t) := by
  induction n generalizing k j l t p q with
  | zero => exact .nil
  | succ n ih =>
    by_cases e : k ∈ j
    · cases j with
      | nil => contradiction
      | cons m j =>
        obtain ⟨may,ord2⟩ := List.pairwise_cons.mp ord
        have le := lo _ List.mem_cons_self
        have eq : k=m := (List.mem_cons.mp e).resolve_right fun t =>
          (not_lt_of_ge le) (may k t)
        subst m
        have low : ∀ v ∈ j, k+1≤v := may
        have high : ∀ v ∈ j, v<k+1+n := by
          intro v hv
          have u := hi v (List.mem_cons_of_mem _ hv)
          omega
        have no : k ∉ j := fun u => lt_irrefl _ (may k u)
        cases h with
        | nil => contradiction
        | @izq x l t p q v g r h =>
          rw [Tuplas.elegir,Tuplas.elegir,llenar_activo,llenar_hueco (en_subtupla q no)]
          exact .paso (Concierto.unilateral v.1 v.2 g)
            (r.restringir Subset.rfl (llenar_zona _ _ _ _)) (precede_vacia _)
            (ih h (Nat.succ.inj len) ord2 low high)
        | @der y l t p q v g r h =>
          rw [Tuplas.elegir,Tuplas.elegir,llenar_hueco (en_subtupla p no),llenar_activo]
          exact .paso (Concierto.unilateral v.1 v.2 g).girar
            (precede_vacia _) (r.restringir Subset.rfl (llenar_zona _ _ _ _))
            (ih h (Nat.succ.inj len) ord2 low high)
        | @ambas x y l t p q v r s h =>
          rw [Tuplas.elegir,Tuplas.elegir,llenar_activo,llenar_activo]
          exact .paso v (r.restringir Subset.rfl (llenar_zona _ _ _ _))
            (s.restringir Subset.rfl (llenar_zona _ _ _ _))
            (ih h (Nat.succ.inj len) ord2 low high)
    rw [llenar_hueco (en_subtupla p e),llenar_hueco (en_subtupla q e)]
    refine .paso (Concierto.pasivo μ) (precede_vacia _) (precede_vacia _)
      (ih h len ord ?_ ?_)
    · intro v hv
      exact Nat.lt_of_le_of_ne (lo v hv) (fun a => e (a.symm ▸ hv))
    intro v hv
    have u := hi v hv
    omega

end Particion592.Interaccion
#print axioms Particion592.Interaccion.lleno
