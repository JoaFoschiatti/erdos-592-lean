import EmitirK

/-! # Deducción de la cláusula vacía en el caso 17 -/
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso16
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

noncomputable def iniciales : Banco := tomaBanco% "datos/R16.locales"
noncomputable def condiciones : Banco := tomaBanco% "datos/R16.perfiles"
noncomputable def bancoTotal : Banco := .rama iniciales condiciones

#certificar_cadenas bancoTotal conflicto "datos/R16.prueba"

theorem refutacion : Sigue bancoTotal 0 := conflicto
#print axioms refutacion

end Particion592.Nucleo.Caso16
