import RamseyCuatro
import ReduccionPositiva
import Anclaje

/-! Los tres casos iniciales del problema. -/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos
open Rangos (Copia)
namespace Pequenos

def Solucion (a : Ord) := ∀ G : Ord → Ord → Prop,
  (∀ x y z, G x y → G x z → G y z → False) →
  ∃ f : Ord → Ord, (∀ i < a, f i < a) ∧
    ∀ i j, i<j → j<a → f i < f j ∧ ¬G (f i) (f j)

theorem suficiente {β : Ord} (h : Solucion (ω^β)) : Particion (ω^β) := by
  intro R B c
  classical
  by_cases a : ∃ S, B.IsClique S ∧ #S=3
  · exact .inr a
  left
  obtain ⟨F,_,crece⟩ := entera β
  obtain ⟨f,mem,ord⟩ := h (fun i j => B.Adj (F i) (F j))
    (fun _ _ _ u v w => a (terna B u v w))
  let S := (F ∘ f) '' Iio (ω^β)
  have copia : Copia (· < ·) S (ω^β) :=
    ⟨F ∘ f,fun i hi => ⟨i,hi,rfl⟩,fun i j ij hj => crece _ _ (ord i j ij hj).1 (mem _ hj)⟩
  refine ⟨S,?_,tipo_alto S copia.alta⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
  rw [← c.symm.compl_eq]
  apply (SimpleGraph.compl_adj B _ _).mpr
  refine ⟨ne,?_⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact (ord _ _ l hj).2
  · exact (ne rfl).elim
  · exact fun t => (ord _ _ l hi).2 t.symm

theorem cero : Particion (ω^(0 : Ord)) := by
  apply suficiente
  rw [opow_zero]
  intro _ _
  refine ⟨id,fun _ h => h,?_⟩
  intro i j h k
  have e := Order.lt_one_iff.mp k
  rw [e] at h
  exact (not_lt_zero h).elim

open Particion592.Rangos.Anclaje (natural_eq resto)
open Ramsey

theorem uno : Particion (ω^(1 : Ord)) := by
  apply suficiente
  rw [opow_one]
  intro G t
  obtain ⟨s,h,q⟩ := filas (fun _ n => (n : Ord)) t
  refine ⟨fun x => ↑(s (fin 0 (Rangos.Anclaje.natural x))),fun _ _ => natCast_lt_omega0 _,?_⟩
  intro i j ij hj
  have l : Rangos.Anclaje.natural i < Rangos.Anclaje.natural j := by
    apply Nat.cast_lt (α:=Ord) |>.mp
    rw [← natural_eq (ij.trans hj),← natural_eq hj]
    exact ij
  refine ⟨?_,q _ _ _ _ (.inr ⟨rfl,l⟩)⟩
  apply Nat.cast_lt (α:=Ord) |>.mpr
  apply h
  have := Nat.pair_lt_pair_right 0 l
  unfold fin;omega

def codigo (i j : ℕ) : Ord := ω*(i:Ord)+(j:Ord)

theorem fin_fila (i j : ℕ) : codigo i j < ω*((i:Ord)+1) := by
  unfold codigo
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)

theorem cota (i j : ℕ) : codigo i j < ω*ω := by
  have k : (i:Ord)+1 < ω := by simpa using (natCast_lt_omega0 (i+1) : (↑(i+1):Ord)<ω)
  exact (fin_fila i j).trans (mul_lt_mul_of_pos_left k omega0_pos)

theorem lex {i j k l : ℕ} (p : i < k ∨ (i=k ∧ j<l)) : codigo i j < codigo k l := by
  rcases p with t|⟨rfl,t⟩
  · have e : (i:Ord)+1 ≤ (k:Ord) := by exact_mod_cast (show i+1≤k from t)
    exact (fin_fila i j).trans_le
      ((mul_le_mul_of_nonneg_left e zero_le).trans le_self_add)
  · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr t)

theorem dos : Particion (ω^(2 : Ord)) := by
  apply suficiente
  rw [← one_add_one_eq_two,opow_add,opow_one]
  intro G t
  obtain ⟨s,h,q⟩ := filas codigo t
  let a := fun x : Ord => Rangos.Anclaje.natural (x/ω)
  let b := fun x : Ord => Rangos.Anclaje.natural (x%ω)
  refine ⟨fun x => codigo (s (Ramsey.inicio (a x))) (s (fin (a x) (b x))),fun _ _ => cota _ _,?_⟩
  intro x y xy hy
  have l : a x < a y ∨ (a x = a y ∧ b x < b y) := by
    have p := (lt_mul_iff_div_lt omega0_pos.ne').mp (xy.trans hy)
    have r := (lt_mul_iff_div_lt omega0_pos.ne').mp hy
    unfold a b
    rcases (Ordinal.div_le_left xy.le ω).eq_or_lt with e|l
    · right
      rw [e]
      refine ⟨rfl,?_⟩
      have z := resto xy e
      apply Nat.cast_lt (α:=Ord) |>.mp
      rwa [← natural_eq (mod_lt x omega0_pos.ne'),← natural_eq (mod_lt y omega0_pos.ne')]
    left
    apply Nat.cast_lt (α:=Ord) |>.mp
    rwa [← natural_eq p,← natural_eq r]
  refine ⟨lex ?_,q _ _ _ _ l⟩
  rcases l with u|⟨u,v⟩
  · left;apply h;unfold Ramsey.inicio;omega
  · right
    rw [u]
    refine ⟨rfl,h ?_⟩
    have := Nat.pair_lt_pair_right (a y) v
    unfold fin;omega

end Pequenos
end Particion592.Modelos
#print axioms Particion592.Modelos.Pequenos.cero
#print axioms Particion592.Modelos.Pequenos.uno
#print axioms Particion592.Modelos.Pequenos.dos
