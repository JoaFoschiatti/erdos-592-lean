import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import ReduccionFinal

/-!
# La reducción desde una sola cobertura de palabras hasta Erdős 592

Son teoremas condicionales. La entrada «datos» es el enunciado que
comprueban los dos verificadores externos. La entrada «clasico» está
publicada y solo se requiere para la pregunta en toda su generalidad.
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal
open Particion592.Modelos

theorem erdos592_omega_cubo (datos : Perfiles 15) :
    OrdinalCardinalRamsey (ω^(ω^(3:Ordinal.{0}))) (ω^(ω^(3:Ordinal.{0}))) 3 :=
  primer_interior datos (by decide)

theorem erdos592_tres_por_perfiles (datos : Perfiles 15)
    {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 ↔
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  tres_por_perfiles datos (by decide) le lt num

theorem erdos592_clasificacion_por_perfiles (clasico : HastaDos) (datos : Perfiles 15)
    (β : Ordinal.{0}) (num : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^β) (ω^β) 3 ↔ Particion592.Rangos.Candidato β :=
  clasificacion_por_perfiles clasico datos (by decide) β num

theorem erdos592_ordinal_por_perfiles (clasico : HastaDos) (datos : Perfiles 15)
    (α : Ordinal.{0}) (num : α.card ≤ ℵ₀) :
    OrdinalCardinalRamsey α α 3 ↔ Particion592.Rangos.OrdenCandidato α :=
  ordenes_por_perfiles clasico datos (by decide) α num

#print Perfiles
#print HastaDos
#print Particion592.Rangos.Admisible
#print Particion592.Rangos.Candidato
#check erdos592_omega_cubo
#print axioms erdos592_omega_cubo
#check erdos592_tres_por_perfiles
#print axioms erdos592_tres_por_perfiles
#check erdos592_clasificacion_por_perfiles
#print axioms erdos592_clasificacion_por_perfiles
#check erdos592_ordinal_por_perfiles
#print axioms erdos592_ordinal_por_perfiles
