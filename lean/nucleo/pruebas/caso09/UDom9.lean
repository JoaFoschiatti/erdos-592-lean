import ConCaso9
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista9 := tomaVentana% "datos/U-c9.ventana"
private noncomputable def moldes9 := tomaMoldes% "datos/U-c9.moldes"
private theorem fiel9 : Fidedigna vista9 Caso9.universal := fidedigna (by decide +kernel)
private theorem corte9 :
    probarDominio vista9 principal cortes Caso9.columnas moldes9 (campo Final.p.b 59) :=
  by decide +kernel

theorem cubre9 : Logrado maestro (campo Final.p.b 59) :=
  dominio_bien fiel9 vista_principal verificar_cortes corte9 Caso9.casoResuelto
#print axioms cubre9
end Particion592.Nucleo.Superior
