import ConCaso4
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista4 := tomaVentana% "datos/U-c4.ventana"
private noncomputable def moldes4 := tomaMoldes% "datos/U-c4.moldes"
private theorem fiel4 : Fidedigna vista4 Caso4.universal := fidedigna (by decide +kernel)
private theorem corte4 :
    probarDominio vista4 principal cortes Caso4.columnas moldes4 (campo Final.p.b 54) :=
  by decide +kernel

theorem cubre4 : Logrado maestro (campo Final.p.b 54) :=
  dominio_bien fiel4 vista_principal verificar_cortes corte4 Caso4.casoResuelto
#print axioms cubre4
end Particion592.Nucleo.Superior
