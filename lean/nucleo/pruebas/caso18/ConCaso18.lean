import ProCaso18N22
import ProCaso18N23
import ProCaso18N24
import ProCaso18N25
import LigaCaso18
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso18
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama pg22Banco pg23Banco) (Coleccion.rama pg24Banco pg25Banco))
noncomputable def universal : Mundo := completar baseL bancosL [pg22extra,pg23extra,pg24extra,pg25extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (pg22Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg23Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg24Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg25Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))

#trasladar conjuntoP condiciones ordenP "datos/P18.cam" "datos/R18.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso18
