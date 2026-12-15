import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s24 : Sector := tomaSector% "datos/U-s24.sec"
private theorem s24f0 : s24.bien maestro := by decide +kernel
private theorem s24f1 : s24.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s24f2 : s24.busca maestro s24.grupo.t.a s24.grupo.d.a s24.grupo.a := by decide +kernel
private theorem s24f3 : s24.busca maestro s24.grupo.t.b s24.grupo.d.b s24.grupo.l := by decide +kernel
private theorem s24f4 : s24.busca maestro s24.grupo.t.c s24.grupo.d.c s24.grupo.c := by decide +kernel
private theorem s24f5 : enlaza maestro s24.grupo.t s24.grupo.d 1 s24.grupo.u := by decide +kernel
private theorem s24f6 : enlaza maestro s24.grupo.t s24.grupo.d 2 s24.grupo.v := by decide +kernel
private theorem s24f7 : enlaza maestro s24.grupo.t s24.grupo.d 3 s24.grupo.w := by decide +kernel
private theorem s24f8 : exporta maestro s24.grupo.k s24.grupo.t s24.grupo.p := by decide +kernel

private theorem control24 : Completa maestro s24 :=
  ⟨s24f0,s24f1,s24f2,s24f3,s24f4,s24f5,s24f6,s24f7,s24f8⟩

noncomputable def bloque24 : Lote := ⟨s24.grupo.k,s24.grupo.p⟩
theorem valida24 : Lote.vale maestro bloque24 := control24.serie
#print axioms valida24

end Particion592.Nucleo.Superior
