import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import CambiarUniverso

/-!
# El enunciado original sujeto solo a la igualdad de la comprobación finita
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal
open Particion592.Modelos Particion592.Verificador
universe u
variable {d p f : String}

theorem erdos592_cubo_desde_datos (h : comprobar 15 d p f=true) :
    OrdinalCardinalRamsey (ω^(ω^(3:Ordinal.{0}))) (ω^(ω^(3:Ordinal.{0}))) 3 :=
  primer_interior (perfiles_comprobados h) (by decide)

theorem erdos592_tres_desde_datos (h : comprobar 15 d p f=true)
    {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 ↔
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  tres_comprobados h le lt num

theorem erdos592_clasificacion_desde_datos
    (h : comprobar 15 d p f=true) (β : Ordinal.{u}) (num : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^β) (ω^β) 3 ↔ Particion592.Rangos.Candidato β :=
  Particion592.Universos.desde_datos h β num

theorem erdos592_ordinal_desde_datos
    (h : comprobar 15 d p f=true) (α : Ordinal.{u}) (num : α.card ≤ ℵ₀) :
    OrdinalCardinalRamsey α α 3 ↔ Particion592.Rangos.OrdenCandidato α :=
  Particion592.Universos.ordinal_desde_datos h α num

#check erdos592_cubo_desde_datos
#print axioms erdos592_cubo_desde_datos
#check erdos592_tres_desde_datos
#print axioms erdos592_tres_desde_datos
#check erdos592_clasificacion_desde_datos
#print axioms erdos592_clasificacion_desde_datos
#check erdos592_ordinal_desde_datos
#print axioms erdos592_ordinal_desde_datos
