import Partidas

/-!
# Subtuplas ordenadas con un máximo común

La tupla es una lista y la máscara contiene un bit por posición. Efectuar
las proyecciones con máscaras diferentes permite imponer las condiciones
de las dos vistas, incluidas las relativas a las historias ya leídas.
-/

noncomputable section
open Set Filter
namespace Particion592.Tuplas
universe u v

variable {Y : Type u} {I : Type v}

def serie (U : Ultrafilter Y) : ℕ → Ultrafilter (List Y)
  | 0 => pure []
  | n+1 => U.bind fun y => (serie U n).map (List.cons y)

def cupo : List Bool → ℕ
  | [] => 0
  | true::m => cupo m + 1
  | false::m => cupo m

def elegir : List Bool → List Y → List Y
  | [],_ => []
  | _::_,[] => []
  | true::m,y::l => y::elegir m l
  | false::m,_::l => elegir m l

theorem siguiente (U : Ultrafilter Y) (n : ℕ) (P : List Y → Prop) :
    (∀ᶠ l in serie U (n+1), P l) ↔ ∀ᶠ y in U, ∀ᶠ l in serie U n, P (y::l) := Iff.rfl

theorem marginal (U : Ultrafilter Y) (m : List Bool) :
    (serie U m.length).map (elegir m) = serie U (cupo m) := by
  induction m with
  | nil =>
    rw [List.length_nil,cupo,serie,Ultrafilter.map_pure,elegir]
  | cons b m ih =>
    apply Ultrafilter.eq_of_le
    intro A hA
    rw [List.length_cons]
    change ∀ᶠ y in U, ∀ᶠ l in serie U m.length, elegir (b::m) (y::l) ∈ A
    cases b with
    | false =>
      apply Eventually.of_forall
      intro y
      simp only [elegir]
      change A ∈ (serie U m.length).map (elegir m)
      rwa [ih,← show cupo (false::m) = cupo m from rfl]
    | true =>
      have pasa : ∀ᶠ y in U, (List.cons y) ⁻¹' A ∈ serie U (cupo m) := hA
      filter_upwards [pasa] with y h
      simp only [elegir]
      change (List.cons y) ⁻¹' A ∈ (serie U m.length).map (elegir m)
      rwa [ih]

theorem conserva_ultimo (m : List Bool) (l : List Y) (y : Y) (h : m.length=l.length) :
    elegir (m++[true]) (l++[y]) = elegir m l ++ [y] := by
  induction m generalizing l with
  | nil =>
    cases l <;> simp_all [elegir]
  | cons x m ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      rw [List.length_cons,List.length_cons,Nat.succ.injEq] at h
      cases x <;> simp [elegir,ih l h]

theorem cupo_ultimo (m : List Bool) : cupo (m++[true]) = cupo m + 1 := by
  induction m with
  | nil => rfl
  | cons b m ih => cases b <;> simp [cupo,ih]

theorem maximo (U : Ultrafilter Y) {M : Set Y} (hM : M ∈ U) (n : ℕ) :
    ∀ᶠ l in serie U (n+1), ∃ p y, p.length=n ∧ y ∈ M ∧ l = p ++ [y] := by
  induction n with
  | zero =>
    rw [siguiente]
    filter_upwards [hM] with y h
    rw [serie]
    change ∃ p z, List.length p = 0 ∧ z ∈ M ∧ y::[] = p ++ [z]
    exact ⟨[],y,rfl,h,rfl⟩
  | succ n ih =>
    rw [siguiente]
    apply Eventually.of_forall
    intro y
    filter_upwards [ih] with l e
    obtain ⟨p,z,k,s,rfl⟩ := e
    exact ⟨y::p,z,by simp [k],s,rfl⟩

variable {U : Ultrafilter ℕ}

theorem creciente (libre : U.toFilter ≤ atTop) (n N : ℕ) :
    ∀ᶠ l : List ℕ in serie U n, l.length=n ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, N<x := by
  induction n generalizing N with
  | zero =>
    rw [serie]
    change ([] : List ℕ).length=0 ∧ ([] : List ℕ).Pairwise (· < ·) ∧ ∀ x ∈ ([] : List ℕ), N<x
    simp
  | succ n ih =>
    rw [siguiente]
    have alto : ∀ᶠ x in U, N < x := (eventually_gt_atTop N).filter_mono libre
    filter_upwards [alto] with y ny
    filter_upwards [ih y] with l hl
    refine ⟨by simp [hl.1],List.pairwise_cons.mpr ⟨hl.2.2,hl.2.1⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ny
    exact ny.trans (hl.2.2 x h)

/-- Para cualquier familia finita de subpedidos y cualquier condición
grande sobre el máximo existen respuestas comunes sobre todo umbral. -/
theorem simultaneas [Finite I] (libre : U.toFilter ≤ atTop) (n N : ℕ)
    (m : I → List Bool) (hm : ∀ i, (m i).length = n)
    (A : I → Set (List ℕ)) (ha : ∀ i, A i ∈ serie U (cupo (m i)+1))
    {M : Set ℕ} (hM : M ∈ U) :
    ∃ (p : List ℕ) (z : ℕ), p.length=n ∧ z ∈ M ∧ (p++[z]).Pairwise (· < ·) ∧
      (∀ x ∈ p++[z], N<x) ∧ ∀ i, (elegir (m i) p ++ [z]) ∈ A i := by
  have h : ∀ᶠ l in serie U (n+1), ∀ i, elegir (m i ++ [true]) l ∈ A i := by
    rw [eventually_all]
    intro i
    change A i ∈ (serie U (n+1)).map (elegir (m i ++ [true]))
    have eq := marginal U (m i ++ [true])
    rw [List.length_append,hm,List.length_singleton,cupo_ultimo] at eq
    exact eq.symm ▸ ha i
  obtain ⟨l,⟨p,z,len,inM,rfl⟩,⟨_,pw,big⟩,good⟩ :=
    ((maximo U hM n).and ((creciente libre (n+1) N).and h)).exists
  refine ⟨p,z,len,inM,pw,big,?_⟩
  intro i
  rw [← conserva_ultimo _ _ _ ((hm i).trans len.symm)]
  exact good i

end Particion592.Tuplas

#print axioms Particion592.Tuplas.marginal
#print axioms Particion592.Tuplas.simultaneas
