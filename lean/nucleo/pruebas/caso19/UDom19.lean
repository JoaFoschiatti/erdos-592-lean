import ConCaso19
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista19 := tomaVentana% "datos/U-c19.ventana"
private noncomputable def moldes19 := tomaMoldes% "datos/U-c19.moldes"
private theorem fiel19 : Fidedigna vista19 Caso19.universal := fidedigna (by decide +kernel)
private theorem corte19 :
    probarDominio vista19 principal cortes Caso19.columnas moldes19 (campo Final.p.b 69) :=
  by decide +kernel

theorem cubre19 : Logrado maestro (campo Final.p.b 69) :=
  dominio_bien fiel19 vista_principal verificar_cortes corte19 Caso19.casoResuelto
#print axioms cubre19
end Particion592.Nucleo.Superior
