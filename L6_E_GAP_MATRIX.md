# Collatz–Emriye (3n+1) — L6-E Teknik Boşluk ve Sınır Matrisi

Bu belge, **Collatz–Emriye** araştırma çerçevesindeki kanıtlanmış/biçimsel çekirdek bulgular ile açık analitik araştırma sınırlarını net biçimde ayırır. Genel Collatz (3n+1) varsayımının tamamlanmış ispatı iddia edilmemektedir.

## 1. Koşullu İz Tanımı (`L6-B` / `L6-E2` ve `v_2(3x+1)=1`)

- **Koşullu Geçiş Oranları (`L6-E2`):** Adım dizilerindeki geçiş oranları sabit değildir; modüler sınıflar, 2-adik değerlik `v_2` ve önceki rejim/taşıma durumuna bağlı olarak `5/8, 3/5, 7/12, 5/7` gibi değişen oranlar ortaya çıkar.
- **Koşullu Çarpım:** `L` adımlı bir koşullu iz boyunca çarpsal bileşen `P_L = prod_{k=0}^{L-1} r_k` olarak ele alınır; tek bir adımın değil, ardışık rejim geçişlerinin ve kalıcılık/kaçış dengesinin birleşik etkisi incelenir.
- **`v_2(3x+1)=1` Alt-Koridoru:** Tek bir `3x+1` adımı sonrası `v_2(3x+1)=1` gerçekleştiğinde `T_odd(x) = (3x+1)/2` uygulanır ve ardışık `v_2=1` dalında silindir ölçeği `(1/2)^L` biçimindedir. Koridor dışı dallanmalar (`v_2 >= 2`, rezervuar boşalmaları veya sapmalar) kapanmadan genel ispat sayılmaz.
- **Eski `(3/8)^L` İfadesinin Ayrılması:** Sabit `(3/8)^L` ifadesi kanıtlanmış genel kaçış ölçüsü olarak kullanılmaz; mod-16 / frenleme bağlamındaki eski bir kayıt veya sınırlı rejim kestirimi olarak ayrıştırılır.

## 2. Açık Aksiyom ve Sınır Ayrımı

| Katman | Kapsam | Durum |
| :--- | :--- | :--- |
| **Biçimsel / Cebirsel Çekirdek** | `CollatzEmriye_L6_B.lean` (`0 sorry`), modüler özdeşlikler, kuyruk dönüşüm kuralları ve koşullu eşitsizlikler | Koşulları altında biçimsel olarak denetlenebilir |
| **`L6-B` Genel Kapanışı** | Koşullu rejim zincirinin tüm pozitif tam sayılar için küresel kapanışa bağlanması | **Açık problem** |
| **`L6-E1` Koridor Dışı Analizi** | Koridor dışına çıkan veya farklı dallara sapan yörüngelerin genel sayılar için analitik sınırı | **Açık problem** |
| **`RPF` Operatör Sınırı** | Sonlu kesilmiş matris spektral/esas yarıçap bulgularından sonsuz boyutlu operatöre analitik geçiş | **Açık problem** |

## 3. Rejim ve Sınır Testleri

1. **Sabit Çarpan vs. Değişen Oranlar:** `5/8`, `3/5`, `7/12`, `5/7` gibi farklı oranların ardışık geldiği rejimlerde tek bir sabit üslü çarpan tüm yörünge ailesini temsil etmez.
2. **Blok Enerji Eşiği (`3^(m+1) < 2^(m+v_2)`):** `3^(m+1) >= 2^(m+v_2)` olduğu veya `v_2` boşalmasının geciktiği bloklarda tek başına doğrudan daralma garantisi doğmaz; ardışık denge analizi gerekir.
3. **Sonlu Kesim vs. Sonsuz Boyutlu RPF:** Sonlu matris kestirimleri sayısal/spektral gözlem niteliğindedir; sonsuz boyutlu operatör için analitik kanıt tamamlanmadan kesin sınır sayılmaz.
