import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg2extra : Nat := tomaNumero% "datos/U-2.extra"
noncomputable def pg2M : Mundo := presenta baseL 2 pg2extra

private noncomputable def pg2G : Grupo := tomaGrupo% "datos/U-2.serie"
private theorem pg2Gf0 : pg2G.t.bien pg2M.n pg2M.w := by decide +kernel
private theorem pg2Gf1 : buscar pg2M pg2G.b pg2G.mascara pg2G.t.a pg2G.d.a pg2G.a := by decide +kernel
private theorem pg2Gf2 : buscar pg2M pg2G.b pg2G.mascara pg2G.t.b pg2G.d.b pg2G.l := by decide +kernel
private theorem pg2Gf3 : buscar pg2M pg2G.b pg2G.mascara pg2G.t.c pg2G.d.c pg2G.c := by decide +kernel
private theorem pg2Gf4 : enlaza pg2M pg2G.t pg2G.d 1 pg2G.u := by decide +kernel
private theorem pg2Gf5 : enlaza pg2M pg2G.t pg2G.d 2 pg2G.v := by decide +kernel
private theorem pg2Gf6 : enlaza pg2M pg2G.t pg2G.d 3 pg2G.w := by decide +kernel
private theorem reglaspg2G : Reglas pg2M pg2G :=
  ⟨pg2Gf0,pg2Gf1,pg2Gf2,pg2Gf3,pg2Gf4,pg2Gf5,pg2Gf6⟩

private noncomputable def pg2F : Placa := tomaPlaca% "datos/U-2.placa"
private theorem pg2Ff0 : pg2F.normal := by decide +kernel
private theorem pg2Ff1 : sinLetras pg2F.n pg2F.nodos := by decide +kernel
private theorem pg2Ff2 : pg2F.giros := by decide +kernel
private theorem pg2Ff3 : seguidas pg2F.m pg2F.nodos pg2F.cola pg2F.reforzar := by decide +kernel
private theorem pg2Ff4 : presenteEn pg2F.n pg2F.nodos pg2F.pago pg2F.acierto := by decide +kernel
private theorem pg2Ff5 : presenteEn pg2F.n pg2F.nodos pg2F.falta pg2F.fallo := by decide +kernel
private theorem pg2Ff6 : buscar pg2M pg2G.b pg2G.mascara pg2F.idiomas pg2F.destinos pg2F.busqueda := by decide +kernel
private theorem pg2Ff7 : saltos pg2M pg2F.n pg2F.nodos pg2F.falta pg2F.idiomas pg2F.destinos := by decide +kernel
private theorem pg2Ff8 : bordes pg2M.n pg2F.n pg2G.t pg2F.nodos pg2F.pago pg2F.cola := by decide +kernel
private theorem pg2Ff9 : pg2F.publica := by decide +kernel
private theorem listapg2F : Lista pg2M pg2G pg2F :=
  ⟨pg2Ff0,pg2Ff1,pg2Ff2,pg2Ff3,pg2Ff4,pg2Ff5,pg2Ff6,pg2Ff7,pg2Ff8,pg2Ff9⟩

private noncomputable def pg2T : TablaProducto := tomaProducto% "datos/U-2.prod"
private theorem pg2Tf0 : pg2M.w=28 := by decide +kernel
private theorem pg2Tf1 : acaba pg2M.n pg2T.t := by decide +kernel
private theorem pg2Tf2 : registro pg2M.m pg2T.inicio.cant pg2T.t pg2T.inicio.datos := by decide +kernel
private theorem pg2Tf3 : indica pg2M.m pg2T.lista pg2T.inicio.control := by decide +kernel
private theorem pg2Tf4 : carga pg2M.m pg2T.lista pg2T.t pg2T.v pg2T.completar := by decide +kernel
private theorem pg2Tf5 : buscar pg2M pg2T.b pg2T.mascara pg2T.t.a pg2T.d.x pg2T.da := by decide +kernel
private theorem pg2Tf6 : buscar pg2M pg2T.b pg2T.mascara pg2T.t.b pg2T.d.y pg2T.db := by decide +kernel
private theorem pg2Tf7 : enLetra pg2M pg2T.t pg2T.d 1 pg2T.uno := by decide +kernel
private theorem pg2Tf8 : enLetra pg2M pg2T.t pg2T.d 2 pg2T.dos := by decide +kernel
private theorem pg2Tf9 : enLetra pg2M pg2T.t pg2T.d 3 pg2T.tres := by decide +kernel
private theorem pg2Tf10 : porTres pg2M pg2T.t pg2T.v pg2T.d pg2T.separador := by decide +kernel
private theorem prodpg2T : Probada pg2M pg2T :=
  ⟨pg2Tf0,pg2Tf1,pg2Tf2,pg2Tf3,pg2Tf4,pg2Tf5,pg2Tf6,pg2Tf7,pg2Tf8,pg2Tf9,pg2Tf10⟩

private noncomputable def pg2Y0 : Coleccion Testigo := tomaTestigos% "datos/U-2-0.ped"
private theorem okpg2Y0 : pg2Y0.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y1 : Coleccion Testigo := tomaTestigos% "datos/U-2-1.ped"
private theorem okpg2Y1 : pg2Y1.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y2 : Coleccion Testigo := tomaTestigos% "datos/U-2-2.ped"
private theorem okpg2Y2 : pg2Y2.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y3 : Coleccion Testigo := tomaTestigos% "datos/U-2-3.ped"
private theorem okpg2Y3 : pg2Y3.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y4 : Coleccion Testigo := tomaTestigos% "datos/U-2-4.ped"
private theorem okpg2Y4 : pg2Y4.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y5 : Coleccion Testigo := tomaTestigos% "datos/U-2-5.ped"
private theorem okpg2Y5 : pg2Y5.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y6 : Coleccion Testigo := tomaTestigos% "datos/U-2-6.ped"
private theorem okpg2Y6 : pg2Y6.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y7 : Coleccion Testigo := tomaTestigos% "datos/U-2-7.ped"
private theorem okpg2Y7 : pg2Y7.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y8 : Coleccion Testigo := tomaTestigos% "datos/U-2-8.ped"
private theorem okpg2Y8 : pg2Y8.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

private noncomputable def pg2Y9 : Coleccion Testigo := tomaTestigos% "datos/U-2-9.ped"
private theorem okpg2Y9 : pg2Y9.todas
    (Testigo.ver columnas pg2F.carta pg2T.inicio sinGiros) := by decide +kernel

noncomputable def pg2Banco : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoP pg2Y0) (bancoP pg2Y1)) (Coleccion.rama (bancoP pg2Y2) (Coleccion.rama (bancoP pg2Y3) (bancoP pg2Y4)))) (Coleccion.rama (Coleccion.rama (bancoP pg2Y5) (bancoP pg2Y6)) (Coleccion.rama (bancoP pg2Y7) (Coleccion.rama (bancoP pg2Y8) (bancoP pg2Y9)))))

theorem pg2Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg2M A 2) :
    Acredita (Excepcion A columnas) pg2Banco := by
  have a := listapg2F.menu reglaspg2G (M:=A) h
  have u := prodpg2T.correcta (M:=A) h z
  exact (acreditar (acreditar (acreditar (aceptaP z a u (no_gira _) okpg2Y0) (aceptaP z a u (no_gira _) okpg2Y1)) (acreditar (aceptaP z a u (no_gira _) okpg2Y2) (acreditar (aceptaP z a u (no_gira _) okpg2Y3) (aceptaP z a u (no_gira _) okpg2Y4)))) (acreditar (acreditar (aceptaP z a u (no_gira _) okpg2Y5) (aceptaP z a u (no_gira _) okpg2Y6)) (acreditar (aceptaP z a u (no_gira _) okpg2Y7) (acreditar (aceptaP z a u (no_gira _) okpg2Y8) (aceptaP z a u (no_gira _) okpg2Y9)))))

#print axioms pg2Verificado

end Particion592.Nucleo.Superior
