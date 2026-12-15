import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s27 : Sector := tomaSector% "datos/U-s27.sec"
private theorem s27f0 : s27.bien maestro := by decide +kernel
private theorem s27f1 : s27.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s27f2 : s27.busca maestro s27.grupo.t.a s27.grupo.d.a s27.grupo.a := by decide +kernel
private theorem s27f3 : s27.busca maestro s27.grupo.t.b s27.grupo.d.b s27.grupo.l := by decide +kernel
private theorem s27f4 : s27.busca maestro s27.grupo.t.c s27.grupo.d.c s27.grupo.c := by decide +kernel
private theorem s27f5 : enlaza maestro s27.grupo.t s27.grupo.d 1 s27.grupo.u := by decide +kernel
private theorem s27f6 : enlaza maestro s27.grupo.t s27.grupo.d 2 s27.grupo.v := by decide +kernel
private theorem s27f7 : enlaza maestro s27.grupo.t s27.grupo.d 3 s27.grupo.w := by decide +kernel
private theorem s27f8 : exporta maestro s27.grupo.k s27.grupo.t s27.grupo.p := by decide +kernel

private theorem control27 : Completa maestro s27 :=
  ⟨s27f0,s27f1,s27f2,s27f3,s27f4,s27f5,s27f6,s27f7,s27f8⟩

noncomputable def bloque27 : Lote := ⟨s27.grupo.k,s27.grupo.p⟩
theorem valida27 : Lote.vale maestro bloque27 := control27.serie
#print axioms valida27

end Particion592.Nucleo.Superior
