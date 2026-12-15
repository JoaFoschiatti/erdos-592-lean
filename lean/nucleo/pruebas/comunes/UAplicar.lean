import ULec1
import ULec2
import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def todosP : Banco := (Coleccion.rama pg1Banco pg2Banco)
theorem todosA : Acredita (Excepcion maestro columnas) todosP :=
  (acreditar (pg1Verificado base_nula ⟨rfl,rfl,rfl,rfl⟩) (pg2Verificado base_nula ⟨rfl,rfl,rfl,rfl⟩))
#print axioms todosA

noncomputable def caminos : Nat := tomaNumero% "datos/caminosD.bin"

end Particion592.Nucleo.Superior
