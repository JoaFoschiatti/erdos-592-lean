import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import CambiarUniverso
import UCompleto

/-!
# Solución del problema 592 de Erdős

Se usa el predicado de partición de Formal Conjectures. No se importa
ninguna respuesta previa al problema. La cobertura de palabras procede
de las tablas y términos de prueba verificados por el núcleo de Lean.

https://github.com/google-deepmind/formal-conjectures/blob/4e127f6ac19a4dab364af1e8d6cb43a23d47067a/FormalConjectures/ErdosProblems/592.lean
-/

open Cardinal Ordinal
open scoped Cardinal Ordinal
open Particion592.Modelos Particion592.Universos

universe u

theorem erdos592_cobertura : Perfiles 15 := Particion592.Nucleo.Superior.cubre_todas

theorem erdos592_cubo :
    OrdinalCardinalRamsey (ω^(ω^(3:Ordinal.{0}))) (ω^(ω^(3:Ordinal.{0}))) 3 :=
  primer_interior erdos592_cobertura (by decide)

theorem erdos592_tres_terminos {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 ↔
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  tres_por_perfiles erdos592_cobertura (by decide) le lt num

namespace Erdos592

/-- β=1 figura como ω^0. Los coeficientes de Cantor cuentan con su
multiplicidad. En el caso de tres términos, los tres exponentes deben
ser cero o puntos fijos de la exponenciación de base ω. -/
def erdos_592.answer (β : Ordinal.{u}) : Prop :=
  β=0 ∨ β=2 ∨ ∃ γ : Ordinal.{u}, β=ω^γ ∧
    (γ=0 ∨
    (∃ ξ : Ordinal.{u}, γ=ω^ξ) ∨
    (∃ ξ η : Ordinal.{u}, η ≤ ξ ∧ γ=ω^ξ+ω^η) ∨
    (∃ ξ η ζ : Ordinal.{u}, η ≤ ξ ∧ ζ ≤ η ∧ γ=ω^ξ+ω^η+ω^ζ ∧
      (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ)))

theorem erdos_592 (β : Ordinal.{u}) : β.card ≤ ℵ₀ →
    (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ erdos_592.answer β) :=
  fun num => de_potencia erdos592_cobertura (by decide) num

/-- Clasificación del ordinal de partida sin imponer la forma ω^β. -/
theorem todos_los_ordinales (α : Ordinal.{u}) (num : α.card ≤ ℵ₀) :
    OrdinalCardinalRamsey α α 3 ↔
      α=0 ∨ ∃ β : Ordinal.{u}, α=ω^β ∧ erdos_592.answer β :=
  de_ordinal erdos592_cobertura (by decide) num

end Erdos592

#print OrdinalCardinalRamsey
#print Erdos592.erdos_592.answer
#check erdos592_cobertura
#print axioms erdos592_cobertura
#check erdos592_cubo
#print axioms erdos592_cubo
#check erdos592_tres_terminos
#print axioms erdos592_tres_terminos
#check Erdos592.todos_los_ordinales
#print axioms Erdos592.todos_los_ordinales
#check Erdos592.erdos_592
#print axioms Erdos592.erdos_592
