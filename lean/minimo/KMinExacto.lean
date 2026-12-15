import KMinCierre
import KMinPosible

/-!
# Atestación completa para una palabra ternaria

El resultado de este archivo no usa la cobertura de todas las palabras.
-/
namespace Particion592.Reflejo.Minimo

theorem exacto (D : Nat) : realizable ejemplo D ↔ 15 ≤ D := by
  refine ⟨minimo_quince,fun h => ?_⟩
  obtain ⟨s,c,r,v,p⟩ := posible
  exact ⟨s,c,r,v,Nat.le_trans p h⟩

theorem cota_optima :
    ∃ w : List Nat, w.length=141 ∧ (∀ h ∈ w, 1≤h ∧ h≤3) ∧
      ∀ D : Nat, realizable w D ↔ 15 ≤ D := by
  refine ⟨ejemplo,by decide +kernel,?_,exacto⟩
  have t : ejemplo.all (fun h => decide (1≤h ∧ h≤3)) = true := by decide +kernel
  exact fun _ e => of_decide_eq_true (List.all_eq_true.mp t _ e)

end Particion592.Reflejo.Minimo
#print Particion592.Reflejo.realizable
#check Particion592.Reflejo.Minimo.cota_optima
#print axioms Particion592.Reflejo.Minimo.cota_optima
