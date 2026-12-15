import ProCaso1N2
import LigaCaso1
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso1
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := pg2Banco
noncomputable def universal : Mundo := completar baseL bancosL [pg2extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (pg2Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)

#trasladar conjuntoP condiciones ordenP "datos/P1.cam" "datos/R1.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso1
