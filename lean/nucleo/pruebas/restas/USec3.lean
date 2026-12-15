import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s3 : Sector := tomaSector% "datos/U-s3.sec"
private theorem s3f0 : s3.bien maestro := by decide +kernel
private theorem s3f1 : s3.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s3f2 : s3.busca maestro s3.grupo.t.a s3.grupo.d.a s3.grupo.a := by decide +kernel
private theorem s3f3 : s3.busca maestro s3.grupo.t.b s3.grupo.d.b s3.grupo.l := by decide +kernel
private theorem s3f4 : s3.busca maestro s3.grupo.t.c s3.grupo.d.c s3.grupo.c := by decide +kernel
private theorem s3f5 : enlaza maestro s3.grupo.t s3.grupo.d 1 s3.grupo.u := by decide +kernel
private theorem s3f6 : enlaza maestro s3.grupo.t s3.grupo.d 2 s3.grupo.v := by decide +kernel
private theorem s3f7 : enlaza maestro s3.grupo.t s3.grupo.d 3 s3.grupo.w := by decide +kernel
private theorem s3f8 : exporta maestro s3.grupo.k s3.grupo.t s3.grupo.p := by decide +kernel

private theorem control3 : Completa maestro s3 :=
  ⟨s3f0,s3f1,s3f2,s3f3,s3f4,s3f5,s3f6,s3f7,s3f8⟩

noncomputable def bloque3 : Lote := ⟨s3.grupo.k,s3.grupo.p⟩
theorem valida3 : Lote.vale maestro bloque3 := control3.serie
#print axioms valida3

end Particion592.Nucleo.Superior
