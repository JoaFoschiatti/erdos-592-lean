import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s45 : Sector := tomaSector% "datos/U-s45.sec"
private theorem s45f0 : s45.bien maestro := by decide +kernel
private theorem s45f1 : s45.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s45f2 : s45.busca maestro s45.grupo.t.a s45.grupo.d.a s45.grupo.a := by decide +kernel
private theorem s45f3 : s45.busca maestro s45.grupo.t.b s45.grupo.d.b s45.grupo.l := by decide +kernel
private theorem s45f4 : s45.busca maestro s45.grupo.t.c s45.grupo.d.c s45.grupo.c := by decide +kernel
private theorem s45f5 : enlaza maestro s45.grupo.t s45.grupo.d 1 s45.grupo.u := by decide +kernel
private theorem s45f6 : enlaza maestro s45.grupo.t s45.grupo.d 2 s45.grupo.v := by decide +kernel
private theorem s45f7 : enlaza maestro s45.grupo.t s45.grupo.d 3 s45.grupo.w := by decide +kernel
private theorem s45f8 : exporta maestro s45.grupo.k s45.grupo.t s45.grupo.p := by decide +kernel

private theorem control45 : Completa maestro s45 :=
  ⟨s45f0,s45f1,s45f2,s45f3,s45f4,s45f5,s45f6,s45f7,s45f8⟩

noncomputable def bloque45 : Lote := ⟨s45.grupo.k,s45.grupo.p⟩
theorem valida45 : Lote.vale maestro bloque45 := control45.serie
#print axioms valida45

end Particion592.Nucleo.Superior
