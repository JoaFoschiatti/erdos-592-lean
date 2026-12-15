import ConCaso14
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista14 := tomaVentana% "datos/U-c14.ventana"
private noncomputable def moldes14 := tomaMoldes% "datos/U-c14.moldes"
private theorem fiel14 : Fidedigna vista14 Caso14.universal := fidedigna (by decide +kernel)
private theorem corte14 :
    probarDominio vista14 principal cortes Caso14.columnas moldes14 (campo Final.p.b 64) :=
  by decide +kernel

theorem cubre14 : Logrado maestro (campo Final.p.b 64) :=
  dominio_bien fiel14 vista_principal verificar_cortes corte14 Caso14.casoResuelto
#print axioms cubre14
end Particion592.Nucleo.Superior
