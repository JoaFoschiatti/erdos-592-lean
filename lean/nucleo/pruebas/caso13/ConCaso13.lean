import ProCaso13N3
import LigaCaso13
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso13
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := pg3Banco
noncomputable def universal : Mundo := completar baseL bancosL [pg3extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (pg3Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)

#trasladar conjuntoP condiciones ordenP "datos/P13.cam" "datos/R13.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso13
