public class Host {
    public interface Hears {
        String heard(String text, int count);
    }

    static native String greet(String name, long times);
    static native int tell(Hears hears, int threads);

    public static void main(String[] words) throws Exception {
        System.load(words[0]);
        System.out.println(greet("Ré \ud83d\ude00", 3));
        java.util.concurrent.atomic.AtomicInteger all = new java.util.concurrent.atomic.AtomicInteger();
        Hears hears = (text, count) -> {
            all.addAndGet(count);
            return text + "!";
        };
        System.out.println(tell(hears, 4) + " " + all.get());
        Thread[] many = new Thread[8];
        for (int i = 0; i < many.length; i++) {
            many[i] = new Thread(() -> {
                for (int n = 0; n < 500; n++) greet("x", n % 5);
            });
            many[i].start();
        }
        for (Thread t : many) t.join();
        System.out.println(greet("", 0) + ".");
    }
}
