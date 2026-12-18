import Grafos
import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph

/-!
A check of the consequence of Theorem 1.1 for C. Darby,
Negative partition relations for ordinals, Conjecture 6.9, p. 222.
An additive normal form of length three is written with one power
of omega per term, with repetitions, in nonincreasing order.
This version uses only the graph obstruction and the statement predicate.
It does not import the positive construction or the word certificates.
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal

namespace Darby69Direct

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
  · intro h
    obtain ⟨R, B, hc, hr, hb⟩ := Particion592.Rangos.ejemplo_omega_mas_dos
    rcases h R B hc with ⟨S, hS, hs⟩ | ⟨T, hT, ht⟩
    · exact hr S hS hs
    · exact hb T hT ht

theorem refutation :
    ¬ (∀ γ : Ordinal.{0}, γ.card ≤ ℵ₀ → threeTerms γ →
      OrdinalCardinalRamsey (ω^(ω^γ)) (ω^(ω^γ)) 3) := by
  intro h
  exact witness.2.2 (h (ω+2) witness.1 witness.2.1)

#print axioms witness
#print axioms refutation
end Darby69Direct
