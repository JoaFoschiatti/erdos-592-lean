import UUnir
import UFinal
import LeerDominiosK

namespace Particion592.Nucleo.Superior

set_option maxHeartbeats 0
set_option maxRecDepth 65536
noncomputable def principal : Ventana := tomaVentana% "datos/U.ventana"
noncomputable def cortes : Lote := ⟨Unir.k,Unir.p⟩
theorem vista_principal : Fidedigna principal maestro := fidedigna (by decide +kernel)
theorem verificar_cortes : Lote.vale maestro cortes := serieUnir

end Particion592.Nucleo.Superior
#print axioms Particion592.Nucleo.Superior.vista_principal
