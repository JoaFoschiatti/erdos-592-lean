import Necesidad
import Pequenos
import TresTerminos

/-!
# Enunciado de la clasificación y dependencias del sentido suficiente

Se separan los resultados conocidos de Schipperus y el paso local
de las tres partidas. Ninguna de esas hipótesis se usa en la necesidad.
-/
noncomputable section
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos
open Rangos (Admisible Candidato)

/-- Las dos relaciones positivas de Schipperus usadas en la demostración. -/
def HastaDos : Prop :=
  (∀ ξ : Ord, (ω^(ω^ξ)).card ≤ ℵ₀ → Particion (ω^(ω^(ω^ξ)))) ∧
  (∀ ξ η : Ord, η ≤ ξ → (ω^(ω^ξ+ω^η)).card ≤ ℵ₀ → Particion (ω^(ω^(ω^ξ+ω^η))))

/-- El paso local solo se pide para las ternas de signo positivo. -/
def Transferencia : Prop :=
  ∀ ξ η ζ : Ord, η ≤ ξ → ζ ≤ η → (ω^(ω^ξ+ω^η+ω^ζ)).card ≤ ℵ₀ →
    permitido ξ → permitido η → permitido ζ → paso_local ξ η ζ

theorem clasificacion (clasico : HastaDos) (locales : Transferencia)
    (β : Ord) (num : β.card ≤ ℵ₀) : Particion (ω^β) ↔ Candidato β := by
  constructor
  · intro h
    by_contra no
    exact (Rangos.negativo_global num no).negacion h
  rintro (rfl|rfl|⟨γ,rfl,h⟩)
  · exact Pequenos.cero
  · exact Pequenos.dos
  rcases h with rfl|⟨ξ,rfl⟩|⟨ξ,η,p,rfl⟩|⟨ξ,η,ζ,p,q,rfl,u,v,w⟩
  · rw [opow_zero]
    exact Pequenos.uno
  · exact clasico.1 ξ num
  · exact clasico.2 ξ η p num
  exact (tres_condicional p q num (locales ξ η ζ p q num u v w)).mpr ⟨u,v,w⟩

end Particion592.Modelos
#print Particion592.Modelos.HastaDos
#print Particion592.Modelos.Transferencia
#check Particion592.Modelos.clasificacion
#print axioms Particion592.Modelos.clasificacion
