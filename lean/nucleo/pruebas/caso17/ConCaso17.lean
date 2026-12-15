import ProCaso17N101
import ProCaso17N102
import ProCaso17N103
import ProCaso17N104
import LigaCaso17
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso17
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def conjuntoP : Banco := (Coleccion.rama (Coleccion.rama pg101Banco pg102Banco) (Coleccion.rama pg103Banco pg104Banco))
noncomputable def universal : Mundo := completar baseL bancosL [pg101extra,pg102extra,pg103extra,pg104extra]

private theorem pronto : Muerto universal := muerto (by decide +kernel)

private theorem verificados : Acredita (Excepcion universal columnas) conjuntoP :=
  (acreditar (acreditar (pg101Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg102Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)) (acreditar (pg103Verificado pronto ⟨rfl,rfl,rfl,rfl⟩) (pg104Verificado pronto ⟨rfl,rfl,rfl,rfl⟩)))

#trasladar conjuntoP condiciones ordenP "datos/P17.cam" "datos/R17.perfiles"

theorem casoResuelto : Resuelto universal columnas :=
  concluido refutacion (certificaL (ampliar _ _ _)) (ordenP _ verificados)
#print axioms casoResuelto

end Particion592.Nucleo.Caso17
