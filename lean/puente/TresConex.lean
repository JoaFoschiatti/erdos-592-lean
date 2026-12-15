import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import OrdenTotal
open Ordinal Cardinal
open scoped Ordinal Cardinal
open Particion592.Modelos

/-- Necesidad para los tres términos, sin una premisa de partidas. -/
theorem erdos592_necesidad {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀)
    (h : OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3) :
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  permitidos le lt num h

/-- Esta reducción intermedia del lado suficiente usa el paso local
que se estudia en la parte IV del argumento escrito. -/
theorem erdos592_tres_condicional {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀)
    (hlocal : paso_local ξ η ζ) :
    OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 ↔
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  tres_condicional le lt num hlocal

#check erdos592_necesidad
#print axioms erdos592_necesidad
#check erdos592_tres_condicional
#print axioms erdos592_tres_condicional

/-- Enunciado para todo exponente numerable con las dos dependencias
positivas intermedias. La prueba final está en Solucion592. -/
theorem erdos592_clasificacion_condicional (clasico : HastaDos) (juegos : Transferencia)
    (β : Ordinal.{0}) (num : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^β) (ω^β) 3 ↔ Particion592.Rangos.Candidato β :=
  clasificacion clasico juegos β num

#check erdos592_clasificacion_condicional
#print axioms erdos592_clasificacion_condicional

/-- Versión para el ordinal de partida arbitrario. -/
theorem erdos592_ordinal_necesario (α : Ordinal.{0}) (num : α.card ≤ ℵ₀)
    (h : OrdinalCardinalRamsey α α 3) : Particion592.Rangos.OrdenCandidato α := by
  by_contra no
  exact (Particion592.Rangos.necesario_orden num no).negacion h

theorem erdos592_ordinal_condicional (clasico : HastaDos) (juegos : Transferencia)
    (α : Ordinal.{0}) (num : α.card ≤ ℵ₀) :
    OrdinalCardinalRamsey α α 3 ↔ Particion592.Rangos.OrdenCandidato α :=
  todos_los_ordenes clasico juegos α num

#check erdos592_ordinal_necesario
#print axioms erdos592_ordinal_necesario
#check erdos592_ordinal_condicional
#print axioms erdos592_ordinal_condicional
