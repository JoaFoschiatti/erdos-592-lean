import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s33 : Sector := tomaSector% "datos/U-s33.sec"
private theorem s33f0 : s33.bien maestro := by decide +kernel
private theorem s33f1 : s33.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s33f2 : s33.busca maestro s33.grupo.t.a s33.grupo.d.a s33.grupo.a := by decide +kernel
private theorem s33f3 : s33.busca maestro s33.grupo.t.b s33.grupo.d.b s33.grupo.l := by decide +kernel
private theorem s33f4 : s33.busca maestro s33.grupo.t.c s33.grupo.d.c s33.grupo.c := by decide +kernel
private theorem s33f5 : enlaza maestro s33.grupo.t s33.grupo.d 1 s33.grupo.u := by decide +kernel
private theorem s33f6 : enlaza maestro s33.grupo.t s33.grupo.d 2 s33.grupo.v := by decide +kernel
private theorem s33f7 : enlaza maestro s33.grupo.t s33.grupo.d 3 s33.grupo.w := by decide +kernel
private theorem s33f8 : exporta maestro s33.grupo.k s33.grupo.t s33.grupo.p := by decide +kernel

private theorem control33 : Completa maestro s33 :=
  ⟨s33f0,s33f1,s33f2,s33f3,s33f4,s33f5,s33f6,s33f7,s33f8⟩

noncomputable def bloque33 : Lote := ⟨s33.grupo.k,s33.grupo.p⟩
theorem valida33 : Lote.vale maestro bloque33 := control33.serie
#print axioms valida33

end Particion592.Nucleo.Superior
