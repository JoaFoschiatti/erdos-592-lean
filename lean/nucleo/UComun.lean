import UEntrada
import UReflejo
import AgotarK

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private theorem cuenta : 70<Final.k := by decide +kernel
private theorem inicial : alterna principal (resto Final.p 0) := by decide +kernel
private theorem pasa : queda Final.p 70 := by decide +kernel
private theorem opuestos : ultimo Final.p reflejo 70 := by decide +kernel

theorem totalidad (u : Cubiertas maestro Final.p.b 70) : Verificador.Exhaustivo 15 :=
  cubierto serieFinal cuenta u vista_principal inicial pasa reflejo_fiel opuestos

end Particion592.Nucleo.Superior
#print axioms Particion592.Nucleo.Superior.totalidad
