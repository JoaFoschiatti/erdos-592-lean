import DatosConex
import DatosNativos

/-!
# Instancias con evaluación nativa de los tres textos

Esta vía utiliza la evaluación de native_decide y confía en el compilador.
Las implicaciones de DatosConex se pueden verificar sin esta extensión.
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal
open Particion592.Modelos Particion592.Verificador

universe u

theorem erdos592_cubo_nativo :
    OrdinalCardinalRamsey (ω^(ω^(3:Ordinal.{0}))) (ω^(ω^(3:Ordinal.{0}))) 3 :=
  erdos592_cubo_desde_datos calculo

theorem erdos592_tres_nativo {ξ η ζ : Ordinal.{0}} (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^(ω^(ω^ξ+ω^η+ω^ζ))) (ω^(ω^(ω^ξ+ω^η+ω^ζ))) 3 ↔
    (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ) :=
  erdos592_tres_desde_datos calculo le lt num

theorem erdos592_clasificacion_nativa
    (β : Ordinal.{u}) (num : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^β) (ω^β) 3 ↔ Particion592.Rangos.Candidato β :=
  erdos592_clasificacion_desde_datos calculo β num

theorem erdos592_ordinal_nativo
    (α : Ordinal.{u}) (num : α.card ≤ ℵ₀) :
    OrdinalCardinalRamsey α α 3 ↔ Particion592.Rangos.OrdenCandidato α :=
  erdos592_ordinal_desde_datos calculo α num

#check erdos592_cubo_nativo
#print axioms erdos592_cubo_nativo
#check erdos592_tres_nativo
#print axioms erdos592_tres_nativo
#check erdos592_clasificacion_nativa
#print axioms erdos592_clasificacion_nativa
#check erdos592_ordinal_nativo
#print axioms erdos592_ordinal_nativo
