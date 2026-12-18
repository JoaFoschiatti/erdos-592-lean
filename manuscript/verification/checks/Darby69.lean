import Terminos592

/-!
A check of the consequence of Theorem 1.1 for C. Darby,
Negative partition relations for ordinals, Conjecture 6.9, p. 222.
An additive normal form of length three is written with one power
of omega per term, with repetitions, in nonincreasing order.
The proof uses the explicit obstruction in the original Lean archive.
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Darby69

def threeTerms (γ : Ordinal.{0}) : Prop :=
  ∃ ξ η ζ : Ordinal.{0}, ζ ≤ η ∧ η ≤ ξ ∧ γ = ω^ξ + ω^η + ω^ζ

theorem witness :
    ((ω : Ordinal.{0}) + 2).card ≤ ℵ₀ ∧
    threeTerms (ω + 2) ∧
    ¬ OrdinalCardinalRamsey (ω^(ω^((ω : Ordinal.{0}) + 2)))
      (ω^(ω^((ω : Ordinal.{0}) + 2))) 3 := by
  refine ⟨?_, ⟨1, 0, 0, le_rfl, zero_le, ?_⟩, ?_⟩
  · rw [card_add, Cardinal.add_le_aleph0, card_omega0, card_ofNat]
    exact ⟨le_rfl, by simp⟩
  · rw [opow_one, opow_zero, add_assoc, one_add_one_eq_two]
  · exact fun h => Erdos592.omega_mas_dos (Erdos592.colores_de_grafos h)

theorem refutation :
    ¬ (∀ γ : Ordinal.{0}, γ.card ≤ ℵ₀ → threeTerms γ →
      OrdinalCardinalRamsey (ω^(ω^γ)) (ω^(ω^γ)) 3) := by
  intro h
  exact witness.2.2 (h (ω+2) witness.1 witness.2.1)

#print axioms witness
#print axioms refutation
end Darby69
