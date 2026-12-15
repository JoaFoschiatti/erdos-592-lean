import ConCaso11
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista11 := tomaVentana% "datos/U-c11.ventana"
private noncomputable def moldes11 := tomaMoldes% "datos/U-c11.moldes"
private theorem fiel11 : Fidedigna vista11 Caso11.universal := fidedigna (by decide +kernel)
private theorem corte11 :
    probarDominio vista11 principal cortes Caso11.columnas moldes11 (campo Final.p.b 61) :=
  by decide +kernel

theorem cubre11 : Logrado maestro (campo Final.p.b 61) :=
  dominio_bien fiel11 vista_principal verificar_cortes corte11 Caso11.casoResuelto
#print axioms cubre11
end Particion592.Nucleo.Superior
