import Cuatro
import Anclaje

/-!
# El sentido necesario para todo exponente numerable

La forma de Cantor se obtiene por inducción en el resto después
de retirar una sola copia de la mayor potencia de ω disponible.
No se presupone una clasificación de los casos positivos.
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w

/-- Potencias admisibles de tres términos, o casos de menos términos. -/
def Admisible (γ : O.{w}) : Prop :=
  γ=0 ∨
  (∃ ξ : O.{w}, γ=ω^ξ) ∨
  (∃ ξ η : O.{w}, η ≤ ξ ∧ γ=ω^ξ+ω^η) ∨
  (∃ ξ η ζ : O.{w}, η ≤ ξ ∧ ζ ≤ η ∧ γ=ω^ξ+ω^η+ω^ζ ∧
     (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ))

/-- Conjunto propuesto de exponentes de Erdős 592.
El caso β=1 corresponde también a γ=0. -/
def Candidato (β : O.{w}) : Prop :=
  β=0 ∨ β=2 ∨ ∃ γ : O.{w}, β=ω^γ ∧ Admisible γ

inductive Forma : O.{w} → Prop
  | vacia : Forma 0
  | uno (ξ : O.{w}) : Forma (ω^ξ)
  | dos (ξ η : O.{w}) (p : η ≤ ξ) : Forma (ω^ξ+ω^η)
  | tres (ξ η ζ : O.{w}) (p : η ≤ ξ) (q : ζ ≤ η) : Forma (ω^ξ+ω^η+ω^ζ)
  | cuatro (τ ξ η ζ υ : O.{w}) (p : η ≤ ξ) (q : ζ ≤ η) (r : υ ≤ ζ) :
      Forma (τ+ω^ξ+ω^η+ω^ζ+ω^υ)

theorem forma (γ : O.{w}) : Forma γ := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    by_cases cero : γ=0
    · rw [cero];exact .vacia
    let i := log ω γ
    have lt : γ-ω^i < γ := sub_omega0_opow_log_lt cero
    have sum : ω^i + (γ-ω^i) = γ := Ordinal.add_sub_cancel_of_le (opow_log_le_self ω cero)
    have l : ∀ ξ : O.{w}, ω^ξ ≤ γ-ω^i → ξ ≤ i :=
      fun _ k => le_log_of_opow_le one_lt_omega0 (k.trans lt.le)
    conv => arg 1; rw [← sum]
    have normal := ih _ lt
    generalize γ-ω^i = x at l normal ⊢
    cases normal with
    | vacia => rw [add_zero];exact .uno _
    | uno ξ => exact .dos _ _ (l ξ le_rfl)
    | dos ξ η p =>
      rw [← add_assoc]
      exact .tres _ _ _ (l ξ le_self_add) p
    | tres ξ η ζ p q =>
      rw [← add_assoc,← add_assoc]
      have k := Forma.cuatro 0 i ξ η ζ (l ξ (le_self_add.trans le_self_add)) p q
      rwa [zero_add] at k
    | cuatro τ ξ η ζ υ p q r =>
      rw [← add_assoc,← add_assoc,← add_assoc,← add_assoc]
      exact .cuatro _ _ _ _ _ p q r

theorem falla_si_no_admisible {γ : O.{w}} (num : Numerable γ) (no : ¬Admisible γ) :
    Falla (ω^(ω^γ)) := by
  cases forma γ with
  | vacia => exact (no (.inl rfl)).elim
  | uno ξ => exact (no (.inr (.inl ⟨ξ,rfl⟩))).elim
  | dos ξ η p => exact (no (.inr (.inr (.inl ⟨ξ,η,p,rfl⟩)))).elim
  | tres ξ η ζ p q =>
    apply negativo_tres ξ η ζ p q num
    by_contra e
    have ok (i : O.{w}) (n : ¬Ordinario i) : i=0 ∨ ω^i=i := by
      by_cases h : i=0
      · exact .inl h
      exact .inr (by_contra fun t => n ⟨h,t⟩)
    exact no (.inr (.inr (.inr ⟨ξ,η,ζ,p,q,rfl,
      ok ξ (fun t => e (.inl t)),ok η (fun t => e (.inr (.inl t))),
      ok ζ (fun t => e (.inr (.inr t)))⟩)))
  | cuatro τ ξ η ζ υ p q r => exact negativo_cuatro τ ξ η ζ υ p q r num

/-- Toda exclusión del conjunto indicado produce una coloración negativa. -/
theorem negativo_global {β : Ordinal.{w}} (num : β.card ≤ ℵ₀) (no : ¬Candidato β) :
    Falla (ω^β) := by
  by_cases h : ∃ γ : O.{w}, β=ω^γ
  · obtain ⟨γ,rfl⟩ := h
    have k := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num
    exact falla_si_no_admisible (de_cardinal k) (fun t => no (.inr (.inr ⟨γ,rfl,t⟩)))
  exact Anclaje.negativo num (fun t => no (.inl t)) (fun t => no (.inr (.inl t)))
    (fun _ p => h ⟨_,p⟩)

end Particion592.Rangos

#print Particion592.Rangos.Admisible
#print Particion592.Rangos.Candidato
#check Particion592.Rangos.negativo_global
#print axioms Particion592.Rangos.negativo_global
