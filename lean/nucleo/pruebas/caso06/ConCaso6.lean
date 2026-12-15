import ProCaso6N7
import ProCaso6N8
import ProCaso6N9
import ProCaso6N10
import ProCaso6N11
import ProCaso6N12
import LigaCaso6
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso6
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama pg7Banco (Coleccion.rama pg8Banco pg9Banco)) (Coleccion.rama pg10Banco (Coleccion.rama pg11Banco pg12Banco)))
noncomputable def universal : Mundo := completar baseL bancosL [pg7extra,pg8extra,pg9extra,pg10extra,pg11extra,pg12extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (pg7Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg8Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg9Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (pg10Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg11Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg12Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))

#trasladar conjuntoP condiciones ordenP "datos/P6.cam" "datos/R6.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso6
