import NativoConex

/-!
# Erdős 592, vía opcional con evaluación nativa

Esta variante usa un nombre separado. El enunciado y el universo coinciden con la pregunta de Formal Conjectures.
Se importa el predicado original de los dos grafos. La respuesta se escribe
solo en términos de igualdad, orden y aritmética ordinal.

Referencia del enunciado: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/592.lean

La única dependencia de evaluación nativa es el cálculo de la función
pura «comprobar» sobre los tres textos del certificado. La demostración
anterior a sustituir ese cálculo está en DatosConex.
-/
open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Erdos592.Nativa
universe u

/-- β=1 figura aquí como ω^0. Los coeficientes de Cantor cuentan con
su multiplicidad. En los tres términos se exige cero o un punto fijo
para cada uno de los exponentes secundarios. -/
def erdos_592.answer (β : Ordinal.{u}) : Prop :=
  β=0 ∨ β=2 ∨ ∃ γ : Ordinal.{u}, β=ω^γ ∧
    (γ=0 ∨
    (∃ ξ : Ordinal.{u}, γ=ω^ξ) ∨
    (∃ ξ η : Ordinal.{u}, η ≤ ξ ∧ γ=ω^ξ+ω^η) ∨
    (∃ ξ η ζ : Ordinal.{u}, η ≤ ξ ∧ ζ ≤ η ∧ γ=ω^ξ+ω^η+ω^ζ ∧
      (ξ=0 ∨ ω^ξ=ξ) ∧ (η=0 ∨ ω^η=η) ∧ (ζ=0 ∨ ω^ζ=ζ)))

theorem erdos_592 (β : Ordinal.{u}) : β.card ≤ ℵ₀ →
    (OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3 ↔ erdos_592.answer β) :=
  erdos592_clasificacion_nativa β

end Erdos592.Nativa

#print OrdinalCardinalRamsey
#print Erdos592.Nativa.erdos_592.answer
#check Erdos592.Nativa.erdos_592
#print axioms Erdos592.Nativa.erdos_592

-- Mostrar la proposición exacta que introduce la evaluación nativa.
#print Particion592.Verificador.calculo
#print Particion592.Verificador.calculo._native.native_decide.ax_1_1
