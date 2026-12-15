import URestar
import UFinal
import UAplicar
import DirectasK

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private theorem usos : comprobarUnas columnas todosP todosS caminos := by decide +kernel
private theorem listasVacias : elimina todosS rangos Final.p.b 50 := by decide +kernel

theorem casosDirectos : Cubiertas maestro Final.p.b 50 :=
  directas base_nula todosA todasS usos listasVacias

end Particion592.Nucleo.Superior
#print axioms Particion592.Nucleo.Superior.casosDirectos
