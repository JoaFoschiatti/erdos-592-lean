import ProCaso7N7
import ProCaso7N8
import ProCaso7N9
import ProCaso7N10
import ProCaso7N11
import ProCaso7N12
import ProCaso7N13
import ProCaso7N14
import ProCaso7N15
import ProCaso7N16
import ProCaso7N17
import ProCaso7N18
import ProCaso7N19
import ProCaso7N20
import LigaCaso7
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg7Banco (Coleccion.rama pg8Banco pg9Banco)) (Coleccion.rama (Coleccion.rama pg10Banco pg11Banco) (Coleccion.rama pg12Banco pg13Banco))) (Coleccion.rama (Coleccion.rama pg14Banco (Coleccion.rama pg15Banco pg16Banco)) (Coleccion.rama (Coleccion.rama pg17Banco pg18Banco) (Coleccion.rama pg19Banco pg20Banco))))
noncomputable def universal : Mundo := completar baseL bancosL [pg7extra,pg8extra,pg9extra,pg10extra,pg11extra,pg12extra,pg13extra,pg14extra,pg15extra,pg16extra,pg17extra,pg18extra,pg19extra,pg20extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (acreditar (pg7Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg8Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg9Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg10Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg11Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg12Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg13Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))) (acreditar (acreditar (pg14Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg15Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg16Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg17Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg18Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg19Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg20Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))))

#trasladar conjuntoP condiciones ordenP "datos/P7.cam" "datos/R7.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso7
