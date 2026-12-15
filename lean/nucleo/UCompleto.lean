import UComun
import UDirectas
import UDom0
import UDom1
import UDom2
import UDom3
import UDom4
import UDom5
import UDom6
import UDom7
import UDom8
import UDom9
import UDom10
import UDom11
import UDom12
import UDom13
import UDom14
import UDom15
import UDom16
import UDom17
import UDom18
import UDom19

/-!
# Cobertura de todas las palabras impares

Los primeros cincuenta dominios se tratan por restas de perfiles
individuales. Los veinte siguientes se cubren con productos de lenguajes.
Se han verificado también las restas finales y la reflexión.
-/
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem setenta : Cubiertas maestro Final.p.b 70 := by
  intro i hi
  by_cases d : i<50
  · exact casosDirectos i d
  have f : i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨ i=66 ∨ i=67 ∨ i=68 ∨ i=69 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cubre0
  · exact cubre1
  · exact cubre2
  · exact cubre3
  · exact cubre4
  · exact cubre5
  · exact cubre6
  · exact cubre7
  · exact cubre8
  · exact cubre9
  · exact cubre10
  · exact cubre11
  · exact cubre12
  · exact cubre13
  · exact cubre14
  · exact cubre15
  · exact cubre16
  · exact cubre17
  · exact cubre18
  · exact cubre19

theorem cubre_todas : Verificador.Exhaustivo 15 := totalidad setenta

end Particion592.Nucleo.Superior
#print Particion592.Verificador.Exhaustivo
#check Particion592.Nucleo.Superior.cubre_todas
#print axioms Particion592.Nucleo.Superior.cubre_todas
