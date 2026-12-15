import Lean

/-!
# Comparar el recuento por módulo con el de la importación conjunta

Utilidad de inspección de archivos ya compilados. No es parte de la
demostración. Se ejecuta con el mismo LEAN_PATH utilizado por Lean4Lean.
El argumento es la ruta al informe de comprobación por módulo.
-/

open Lean

/-- Convención de recuento de Lean4Lean. Los constructores y recursores
se generan al declarar el tipo inductivo. Se cuenta una declaración por
cada bloque inductivo mutuo. -/
private def contar (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe || ci.isPartial then false else
  match ci with
  | .ctorInfo _ | .recInfo _ => false
  | .inductInfo v => v.all.head? == some v.name
  | _ => true

def main (args : List String) : IO Unit := do
  let [ruta] := args | throw <| IO.userError "Se requiere el informe por módulo."
  initSearchPath (← findSysroot)
  let lineas := (← IO.FS.readFile ruta).splitOn "\n"
  let mut esperadas : Std.HashMap Name Nat := {}
  for l in lineas do
    if l.isEmpty || l.startsWith "Total " then continue
    let [nombre, n] := l.splitOn " " | throw <| IO.userError "Formato incorrecto."
    let some k := n.toNat? | throw <| IO.userError "Recuento incorrecto."
    esperadas := esperadas.insert nombre.toName k
  let env ← importModules #[{module := `Auditoria592}] {} (trustLevel := 0)
  let mut propios : Std.HashMap Name Name := {}
  let mut biblioteca : Std.HashSet Name := {}
  let mut cuenta := 0
  let mut modulos := 0
  let mut repeticiones := 0
  for mod in env.header.modules, datos in env.header.moduleData do
    if let some n := esperadas[mod.module]? then
      modulos := modulos+1
      let mut actual := 0
      for ci in datos.constants do
        if !contar ci then continue
        actual := actual+1
        if let some otro := propios[ci.name]? then
          IO.println s!"{otro} / {mod.module}    {ci.name}"
          repeticiones := repeticiones+1
        propios := propios.insert ci.name mod.module
      if actual != n then
        throw <| IO.userError s!"No coincide el recuento de {mod.module}."
      cuenta := cuenta+actual
    else
      for ci in datos.constants do
        if contar ci then biblioteca := biblioteca.insert ci.name
  if modulos != esperadas.size then
    throw <| IO.userError "Faltan módulos del informe."
  let mut comunes := 0
  for (k,m) in propios do
    if biblioteca.contains k then
      IO.println s!"Biblioteca / {m}    {k}"
      comunes := comunes+1
  IO.println s!"Informe por módulo comprobado para {modulos} módulos."
  IO.println s!"Suma de los recuentos individuales {cuenta}."
  IO.println s!"Repeticiones internas {repeticiones}."
  IO.println s!"Declaraciones de la biblioteca {biblioteca.size}."
  IO.println s!"Nombres comunes con la biblioteca {comunes}."
  IO.println s!"Total conjunto {propios.size + biblioteca.size - comunes}."
