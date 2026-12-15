import UCompleto
import KMinExacto

/-!
# Mejor cota uniforme para los registros de tres niveles

Esta consecuencia combinatoria no es necesaria para el teorema ordinal.
-/
namespace Particion592.Nucleo
open Reflejo

theorem optimo (D : Nat) :
    (∀ w, ternaria w → w.length%2=1 → realizable w D) ↔ 15≤D := by
  constructor
  · obtain ⟨w,l,c,t⟩ := Minimo.cota_optima
    exact fun f => (t D).mp (f _ c (by rw [l]))
  intro d w v h
  obtain ⟨p,b,k,y⟩ := Superior.cubre_todas w v h
  exact por_perfil h b (by omega) y

end Particion592.Nucleo
#check Particion592.Nucleo.optimo
#print axioms Particion592.Nucleo.optimo
