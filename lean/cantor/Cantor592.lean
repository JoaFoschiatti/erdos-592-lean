import Colores592
import LecturaCNF

/-!
# El problema de Erdős expresado con la forma normal de Cantor de Mathlib

La formulación por colores solo consulta las parejas en orden creciente.
-/
open Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Erdos592
universe u

theorem en_cantor (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    OrdinalCardinalRamsey (ω^β) (ω^β) 3 ↔ Canon.criterio β :=
  (erdos_592 β h).trans (Canon.respuesta β).symm

theorem colores_y_cantor (β : Ordinal.{u}) (h : β.card ≤ ℵ₀) :
    por_colores (ω^β) ↔ Canon.criterio β :=
  (enunciado_con_colores β h).trans (Canon.respuesta β).symm

theorem tres_iguales (s : Ordinal.{u}) (a : ∃ x : Ordinal.{u}, s=ω^x)
    (h : s.card ≤ ℵ₀) :
    por_colores (ω^(ω^(s * 3))) ↔ s=1 ∨ ω^s=s := by
  obtain ⟨x,rfl⟩ := a
  refine (colores_y_cantor _ ?_).trans (Canon.repetido x)
  apply Particion592.Modelos.potencia_numerable
  have t : (3 : Ordinal.{u}) = 1+1+1 := by
    exact_mod_cast (show (3:ℕ)=1+1+1 by rfl)
  rw [t,mul_add,mul_add,mul_one,card_add,Cardinal.add_le_aleph0,
    card_add,Cardinal.add_le_aleph0]
  exact ⟨⟨h,h⟩,h⟩

end Erdos592

#check Erdos592.en_cantor
#print axioms Erdos592.en_cantor
#check Erdos592.colores_y_cantor
#print axioms Erdos592.colores_y_cantor
#check Erdos592.tres_iguales
#print axioms Erdos592.tres_iguales
