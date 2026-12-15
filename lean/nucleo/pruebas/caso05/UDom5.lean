import ConCaso5
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista5 := tomaVentana% "datos/U-c5.ventana"
private noncomputable def moldes5 := tomaMoldes% "datos/U-c5.moldes"
private theorem fiel5 : Fidedigna vista5 Caso5.universal := fidedigna (by decide +kernel)
private theorem corte5 :
    probarDominio vista5 principal cortes Caso5.columnas moldes5 (campo Final.p.b 55) :=
  by decide +kernel

theorem cubre5 : Logrado maestro (campo Final.p.b 55) :=
  dominio_bien fiel5 vista_principal verificar_cortes corte5 Caso5.casoResuelto
#print axioms cubre5
end Particion592.Nucleo.Superior
