import ProCaso19N9
import ProCaso19N10
import ProCaso19N11
import ProCaso19N12
import ProCaso19N13
import ProCaso19N14
import LigaCaso19
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso19
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama pg9Banco (Coleccion.rama pg10Banco pg11Banco)) (Coleccion.rama pg12Banco (Coleccion.rama pg13Banco pg14Banco)))
noncomputable def universal : Mundo := completar baseL bancosL [pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (pg9Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg10Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg11Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (pg12Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg13Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg14Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))

#trasladar conjuntoP condiciones ordenP "datos/P19.cam" "datos/R19.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso19
