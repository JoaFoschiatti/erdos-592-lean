import EmitirK

/-! # Deducción de la cláusula vacía en el caso 10 -/
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso9
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def iniciales : Banco := tomaBanco% "datos/R9.locales"
noncomputable def condiciones : Banco := tomaBanco% "datos/R9.perfiles"
noncomputable def bancoTotal : Banco := .rama iniciales condiciones

#certificar_cadenas bancoTotal conflicto "datos/R9.prueba"

theorem refutacion : Sigue bancoTotal 0 := conflicto
#print axioms refutacion

end Particion592.Nucleo.Caso9
