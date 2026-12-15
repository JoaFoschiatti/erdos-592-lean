import Terminos592
import Optimo592

/-!
# Reunir los resultados y controlar sus dependencias lógicas

Este módulo solo importa pruebas y revisa las declaraciones existentes.
El control de dependencias se añade a la comprobación de tipos.
-/

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let esperados := #[``propext, ``Classical.choice, ``Quot.sound]
  let teoremas := #[
    ``Particion592.Nucleo.Superior.cubre_todas,
    ``Particion592.Nucleo.optimo,
    ``erdos592_cobertura,
    ``erdos592_cubo,
    ``erdos592_tres_terminos,
    ``Erdos592.erdos_592,
    ``Erdos592.todos_los_ordinales,
    ``Erdos592.enunciado_con_colores,
    ``Erdos592.clasificacion,
    ``Erdos592.tres_unidades,
    ``Erdos592.omega_mas_dos,
    ``Erdos592.epsilon_mas_dos]
  for t in teoremas do
    let usados ← collectAxioms t
    for ax in usados do
      unless esperados.contains ax do
        throwError "Dependencia no prevista en {t} ({ax})"
  logInfo m!"Comprobadas las dependencias de {teoremas.size} teoremas."

#check Erdos592.erdos_592
#print axioms Erdos592.erdos_592
