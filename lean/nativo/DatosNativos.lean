import Comprobar

/-!
# Cálculo nativo opcional de la premisa finita

Este módulo trae los tres textos concretos. Usa la base de confianza
de native_decide, esto incluye el compilador. La parte de corrección
matemática del verificador está separada en «comprobar_bien».
-/
namespace Particion592.Verificador

def dominiosTexto : String := include_str "dominios.txt"
def perfilesTexto : String := include_str "perfiles.txt"
def factoresTexto : String := include_str "factores.txt"

theorem calculo : comprobar 15 dominiosTexto perfilesTexto factoresTexto = true := by
  native_decide

theorem lectura_total : Exhaustivo 15 := comprobar_bien calculo

end Particion592.Verificador
#check Particion592.Verificador.calculo
#print axioms Particion592.Verificador.calculo
#print axioms Particion592.Verificador.lectura_total
