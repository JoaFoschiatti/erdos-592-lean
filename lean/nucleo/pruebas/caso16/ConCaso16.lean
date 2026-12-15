import ProCaso16N3
import ProCaso16N4
import LigaCaso16
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso16
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama pg3Banco pg4Banco)
noncomputable def universal : Mundo := completar baseL bancosL [pg3extra,pg4extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (pg3Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg4Verificado pronto ⟨rfl,rfl,rfl,rfl⟩))

#trasladar conjuntoP condiciones ordenP "datos/P16.cam" "datos/R16.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso16
