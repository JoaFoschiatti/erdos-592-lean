import ProCaso10N15
import ProCaso10N16
import ProCaso10N17
import ProCaso10N18
import ProCaso10N19
import ProCaso10N20
import LigaCaso10
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso10
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama pg15Banco (Coleccion.rama pg16Banco pg17Banco)) (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)))
noncomputable def universal : Mundo := completar baseL bancosL [pg15extra,pg16extra,pg17extra,pg18extra,pg19extra,pg20extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (pg15Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg16Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg17Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (pg18Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg19Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg20Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))

#trasladar conjuntoP condiciones ordenP "datos/P10.cam" "datos/R10.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso10
