import ConCaso18
import UEntrada

namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def vista18 := tomaVentana% "datos/U-c18.ventana"
private noncomputable def moldes18 := tomaMoldes% "datos/U-c18.moldes"
private theorem fiel18 : Fidedigna vista18 Caso18.universal := fidedigna (by decide +kernel)
private theorem corte18 :
    probarDominio vista18 principal cortes Caso18.columnas moldes18 (campo Final.p.b 68) :=
  by decide +kernel

theorem cubre18 : Logrado maestro (campo Final.p.b 68) :=
  dominio_bien fiel18 vista_principal verificar_cortes corte18 Caso18.casoResuelto
#print axioms cubre18
end Particion592.Nucleo.Superior
