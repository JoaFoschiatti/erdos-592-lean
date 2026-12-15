import Grafos
import ReduccionPositiva

/-!
# Enunciado conjunto para tres términos de Cantor

La necesidad se obtiene sin hipótesis adicionales. Para la suficiencia
se aísla la condición local de las partidas. Los perfiles combinatorios
y el paso a esa condición se justifican fuera de este archivo.
-/

noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Modelos

variable {ξ η ζ : Ord}

/-- El exponente de un término individual es cero o épsilon. -/
def permitido (i : Ord) : Prop := i=0 ∨ ω^i=i

theorem permitidos (x : η ≤ ξ) (y : ζ ≤ η)
    (num : (ω^(ω^ξ + ω^η + ω^ζ)).card ≤ ℵ₀)
    (h : Particion (ω^(ω^(ω^ξ + ω^η + ω^ζ)))) :
    permitido ξ ∧ permitido η ∧ permitido ζ := by
  have no : ¬ (Rangos.Ordinario ξ ∨ Rangos.Ordinario η ∨ Rangos.Ordinario ζ) := by
    intro bad
    exact (Rangos.negativo_tres ξ η ζ x y
      (Rangos.de_cardinal ((Ordinal.card_le_card
        (right_le_opow _ one_lt_omega0)).trans num)) bad).negacion h
  have ok (i : Ord) (e : ¬Rangos.Ordinario i) : permitido i := by
    by_cases t : i=0
    · exact .inl t
    exact .inr (by_contra fun ne => e ⟨t,ne⟩)
  exact ⟨ok _ (fun a => no (.inl a)),ok _ (fun a => no (.inr (.inl a))),
    ok _ (fun a => no (.inr (.inr a)))⟩

private theorem operable (num : (ω^ξ).card ≤ ℵ₀) (h : permitido ξ) :
    Nonempty (Operacion (ω^ξ)) := by
  apply operacion num
  rcases h with rfl | e
  · exact .inl (opow_zero _)
  exact .inr (congrArg (fun u => ω^u) e)

/-- Hipótesis que corresponde al resto de la demostración escrita.
No se añade como axioma. -/
def paso_local (ξ η ζ : Ord) : Prop :=
  ∀ (x : Operacion (ω^ξ)) (y : Operacion (ω^η)) (z : Operacion (ω^ζ)),
    ∃ n : ℕ, Local (ω^ξ) (ω^η) (ω^ζ) (triple x y z n)

theorem tres_condicional (x : η ≤ ξ) (y : ζ ≤ η)
    (num : (ω^(ω^ξ + ω^η + ω^ζ)).card ≤ ℵ₀) (resto : paso_local ξ η ζ) :
    Particion (ω^(ω^(ω^ξ + ω^η + ω^ζ))) ↔ permitido ξ ∧ permitido η ∧ permitido ζ := by
  refine ⟨permitidos x y num,?_⟩
  rintro ⟨u,v,w⟩
  have g := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num
  have t : (ω^ξ + ω^η).card ≤ ℵ₀ :=
    (Ordinal.card_le_card le_self_add).trans g
  obtain ⟨p⟩ := operable ((Ordinal.card_le_card le_self_add).trans t) u
  obtain ⟨q⟩ := operable ((Ordinal.card_le_card le_add_self).trans t) v
  obtain ⟨r⟩ := operable ((Ordinal.card_le_card le_add_self).trans g) w
  obtain ⟨_,l⟩ := resto p q r
  exact condicional l num

end Particion592.Modelos
#print Particion592.Modelos.paso_local
#check Particion592.Modelos.permitidos
#print axioms Particion592.Modelos.permitidos
#check Particion592.Modelos.tres_condicional
#print axioms Particion592.Modelos.tres_condicional
