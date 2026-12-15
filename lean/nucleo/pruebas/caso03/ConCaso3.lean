import ProCaso3N12
import ProCaso3N13
import ProCaso3N14
import ProCaso3N15
import ProCaso3N16
import ProCaso3N17
import ProCaso3N18
import ProCaso3N19
import LigaCaso3
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso3
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg12Banco pg13Banco) (Coleccion.rama pg14Banco pg15Banco)) (Coleccion.rama (Coleccion.rama pg16Banco pg17Banco) (Coleccion.rama pg18Banco pg19Banco)))
noncomputable def universal : Mundo := completar baseL bancosL [pg12extra,pg13extra,pg14extra,pg15extra,pg16extra,pg17extra,pg18extra,pg19extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (acreditar (pg12Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg13Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg14Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg15Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg16Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg17Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg18Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg19Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))))

#trasladar conjuntoP condiciones ordenP "datos/P3.cam" "datos/R3.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso3
