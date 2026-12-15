import ProCaso4N8
import ProCaso4N9
import ProCaso4N10
import ProCaso4N11
import ProCaso4N12
import ProCaso4N13
import ProCaso4N14
import ProCaso4N15
import ProCaso4N16
import LigaCaso4
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso4
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg8Banco pg9Banco) (Coleccion.rama pg10Banco pg11Banco)) (Coleccion.rama (Coleccion.rama pg12Banco pg13Banco) (Coleccion.rama pg14Banco (Coleccion.rama pg15Banco pg16Banco))))
noncomputable def universal : Mundo := completar baseL bancosL [pg8extra,pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra,pg15extra,pg16extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (acreditar (pg8Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg9Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg10Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg11Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg12Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg13Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg14Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg15Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg16Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))))

#trasladar conjuntoP condiciones ordenP "datos/P4.cam" "datos/R4.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso4
