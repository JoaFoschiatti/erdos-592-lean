import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import Grafos
import Cuatro
import Necesidad
open Ordinal Cardinal
open scoped Ordinal Cardinal
open Particion592.Rangos

universe w

theorem erdos592_negativo (ξ η ζ : Ordinal.{w}) (h1 : η ≤ ξ) (h2 : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀)
    (e : Ordinario ξ ∨ Ordinario η ∨ Ordinario ζ) :
    ¬ OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 :=
  (negativo_tres ξ η ζ h1 h2
    (de_cardinal ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)) e).negacion

#check erdos592_negativo
#print axioms erdos592_negativo

theorem erdos592_cuatro (τ ξ η ζ υ : Ordinal.{w}) (p : η ≤ ξ) (q : ζ ≤ η) (r : υ ≤ ζ)
    (num : (ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ)).card ≤ ℵ₀) :
    ¬ OrdinalCardinalRamsey (ω^(ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ)))
      (ω^(ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ))) 3 :=
  (negativo_cuatro τ ξ η ζ υ p q r
    (de_cardinal ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num))).negacion

#check erdos592_cuatro
#print axioms erdos592_cuatro

/-- La condición propuesta es necesaria para todo exponente numerable.
No se presupone ninguna de las relaciones positivas. -/
theorem erdos592_necesidad_global (β : Ordinal.{w}) (num : β.card ≤ ℵ₀)
    (h : OrdinalCardinalRamsey (ω^β) (ω^β) 3) : Candidato β := by
  by_contra no
  exact (negativo_global num no).negacion h

#check erdos592_necesidad_global
#print axioms erdos592_necesidad_global
