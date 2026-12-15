import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s30 : Sector := tomaSector% "datos/U-s30.sec"
private theorem s30f0 : s30.bien maestro := by decide +kernel
private theorem s30f1 : s30.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s30f2 : s30.busca maestro s30.grupo.t.a s30.grupo.d.a s30.grupo.a := by decide +kernel
private theorem s30f3 : s30.busca maestro s30.grupo.t.b s30.grupo.d.b s30.grupo.l := by decide +kernel
private theorem s30f4 : s30.busca maestro s30.grupo.t.c s30.grupo.d.c s30.grupo.c := by decide +kernel
private theorem s30f5 : enlaza maestro s30.grupo.t s30.grupo.d 1 s30.grupo.u := by decide +kernel
private theorem s30f6 : enlaza maestro s30.grupo.t s30.grupo.d 2 s30.grupo.v := by decide +kernel
private theorem s30f7 : enlaza maestro s30.grupo.t s30.grupo.d 3 s30.grupo.w := by decide +kernel
private theorem s30f8 : exporta maestro s30.grupo.k s30.grupo.t s30.grupo.p := by decide +kernel

private theorem control30 : Completa maestro s30 :=
  ⟨s30f0,s30f1,s30f2,s30f3,s30f4,s30f5,s30f6,s30f7,s30f8⟩

noncomputable def bloque30 : Lote := ⟨s30.grupo.k,s30.grupo.p⟩
theorem valida30 : Lote.vale maestro bloque30 := control30.serie
#print axioms valida30

end Particion592.Nucleo.Superior
