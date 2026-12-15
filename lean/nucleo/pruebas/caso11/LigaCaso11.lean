import ResCaso11
import LocCaso11
import CopiasK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso11
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
#trasladar bancoL iniciales ordenL "datos/L11.cam" "datos/R11.locales"

theorem certificaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) iniciales := ordenL _ (acreditaL z)
#print axioms certificaL
end Particion592.Nucleo.Caso11
