import ResCaso15
import LocCaso15
import CopiasK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso15
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
#trasladar bancoL iniciales ordenL "datos/L15.cam" "datos/R15.locales"

theorem certificaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) iniciales := ordenL _ (acreditaL z)
#print axioms certificaL
end Particion592.Nucleo.Caso15
