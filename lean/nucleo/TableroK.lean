import LotesUnidosK
import LeerEspejoK

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def maestro : Mundo := tomaMundo% "datos/U.mundo"
noncomputable def baseL := maestro
noncomputable def columnas : Cabecera := tomaCabecera% "datos/U.cab"
noncomputable def rangos : Nat := tomaNumero% "datos/U.rangos"

theorem base_nula : Muerto maestro := muerto (by decide +kernel)

end Particion592.Nucleo.Superior
#print axioms Particion592.Nucleo.Superior.base_nula
