import ProCaso12N2
import ProCaso12N3
import LigaCaso12
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso12
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama pg2Banco pg3Banco)
noncomputable def universal : Mundo := completar baseL bancosL [pg2extra,pg3extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (pg2Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg3Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))

#trasladar conjuntoP condiciones ordenP "datos/P12.cam" "datos/R12.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso12
