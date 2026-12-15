import ProCaso8N18
import ProCaso8N19
import ProCaso8N20
import ProCaso8N21
import ProCaso8N22
import ProCaso8N23
import ProCaso8N24
import ProCaso8N25
import ProCaso8N26
import ProCaso8N27
import ProCaso8N28
import ProCaso8N29
import ProCaso8N30
import LigaCaso8
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso8
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama pg18Banco (Coleccion.rama pg19Banco pg20Banco)) (Coleccion.rama pg21Banco (Coleccion.rama pg22Banco pg23Banco))) (Coleccion.rama (Coleccion.rama pg24Banco (Coleccion.rama pg25Banco pg26Banco)) (Coleccion.rama (Coleccion.rama pg27Banco pg28Banco) (Coleccion.rama pg29Banco pg30Banco))))
noncomputable def universal : Mundo := completar baseL bancosL [pg18extra,pg19extra,pg20extra,pg21extra,pg22extra,pg23extra,pg24extra,pg25extra,pg26extra,pg27extra,pg28extra,pg29extra,pg30extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (acreditar (pg18Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg19Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg20Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (pg21Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg22Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg23Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))) (acreditar (acreditar (pg24Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (acreditar (pg25Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg26Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))) (acreditar (acreditar (pg27Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg28Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg29Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg30Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))))

#trasladar conjuntoP condiciones ordenP "datos/P8.cam" "datos/R8.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso8
